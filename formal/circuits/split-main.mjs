// R2: membership_v4 and funds_read have no public outputs, so Picus default mode on them checks nothing. This cuts each
// main template into pieces whose outputs are the main template's own intermediates, copying source lines verbatim
// (anchor-checked), so a fault planted in the real source reaches the piece. Every body statement lands in exactly one
// piece or in `checks` (equalities against public inputs, GLUE.md §8).
//   node split-main.mjs <out dir> | --check        ROOT = the checkout read (default: this repo)

import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join, relative } from "node:path";
import { fileURLToPath } from "node:url";

const HERE = dirname(fileURLToPath(import.meta.url));
const ROOT = process.env.ROOT ?? join(HERE, "..", "..");
const PICUS = "circuits/v4/picus";

const SPLITS = [
  {
    src: "circuits/v4/membership/membership_v4.circom",
    template: "MembershipV4",
    prelude: [["// ess4/mcommit\n", "    return 1871440201759651492984;\n}\n"]],
    checks: ["    tag === t.out;\n", "    role === keeper;\n", "    ctx === c.out;\n"],
    pieces: {
      mem_cred: {
        chunks: [["    component commit = Poseidon(3);\n", "    msg.inputs[4] <== role;\n"]],
        inputs: ["secret", "nullSecret", "expiry", "epoch", "role"],
        outputs: { commitOut: "commit.out", msgOut: "msg.out" },
      },
      mem_sig: {
        chunks: [["    // circomlib's verifier does not check", "    sig.M <== msg.out;\n"]],
        inputs: ["sigR8x", "sigR8y", "issuerAx", "issuerAy", "sigS"],
        extraInputs: ["msgOut"],
        renames: [["msg.out", "msgOut"]],
        outputs: {},
      },
      mem_tag: {
        chunks: [["    component t = Poseidon(5);\n", "    t.inputs[4] "]],
        inputs: ["nullSecret", "roomLo", "roomHi", "nonce"],
        outputs: { tagOut: "t.out" },
      },
      mem_domset: {
        chunks: [
          ["    // Exact set {1, 2, 3}, not a range.\n", "    domainGap * (domain - 3) === 0;\n"],
          [
            "    // role is 0 or 1, and it is 1 exactly when domain is 3.\n",
            "    keeper <== domainIsKeeper.out;\n",
          ],
        ],
        inputs: ["domain"],
        outputs: { domainGapOut: "domainGap", keeperOut: "keeper" },
      },
      mem_domrange: {
        chunks: [
          ["    // 0 < domain < 4, both sides", "    domainBelowFour.out === 1;\n"],
          ["    signal roleLimit;\n", "    roleBelowTwo.out === 1;\n"],
        ],
        inputs: ["domain", "role"],
        outputs: {},
      },
      mem_expiry: {
        chunks: [["    component expiryBits = Num2Bits(64);\n", "    notExpired.out === 1;\n"]],
        inputs: ["expiry", "horizon_ms", "epoch"],
        outputs: {},
      },
      mem_ctx: {
        chunks: [["    component c = Poseidon(6);\n", "    c.inputs[5] <== bindHi;\n"]],
        inputs: ["domain", "roomLo", "roomHi", "bindLo", "bindHi"],
        outputs: { ctxOut: "c.out" },
      },
    },
  },
  {
    src: "circuits/v3/funds_read/funds_read.circom",
    template: "FundsRead",
    params: ["levels"],
    args: ["20"],
    prelude: [],
    checks: [
      "    tree.root === root;\n",
      "    zero.out === 0;\n",
      "    atFloor.out === 1;\n",
      "    commit.out === fee_commit;\n",
    ],
    pieces: {
      fr_owner: {
        chunks: [["    component owner = NotePk();\n", "tree.pathElements[i] <== pathElements[i];\n"]],
        inputs: ["sk", "amount", "blinding", "pathIndices", "pathElements"],
        outputs: { pkOut: "owner.pk", noteOut: "note.out", rootOut: "tree.root" },
      },
      fr_nonzero: {
        chunks: [["    component zero = IsZero();\n", "    zero.in "]],
        inputs: ["amount"],
        outputs: { zeroOut: "zero.out" },
      },
      fr_floor: {
        chunks: [["    // amount < 2^64 (Note's U64)", "    atFloor.in[1] "]],
        inputs: ["fee_min", "amount"],
        outputs: { atFloorOut: "atFloor.out" },
      },
      fr_commit: {
        chunks: [["    component commit = Poseidon(9);\n", "    commit.inputs[8] <== cfg_version;\n"]],
        inputs: ["fee_bps", "fee_min", "fee_max", "fee_pk", "tX", "tY", "fee_salt", "cfg_version"],
        outputs: { commitOut: "commit.out" },
      },
      fr_bind: {
        chunks: [["    signal bindLoSq ", "    signal bindHiSq "]],
        inputs: ["bindLo", "bindHi"],
        outputs: { loSq: "bindLoSq", hiSq: "bindHiSq" },
      },
    },
  },
];

function once(text, needle, what) {
  const at = text.indexOf(needle);
  if (at < 0 || text.indexOf(needle, at + 1) >= 0)
    throw new Error(`${what}: anchor not found exactly once: ${needle}`);
  return at;
}

function cut(text, [start, end], what) {
  const from = once(text, start, what);
  const endAt = once(text, end, what) + end.length;
  const to = end.endsWith("\n") ? endAt : text.indexOf("\n", endAt) + 1;
  if (to <= from) throw new Error(`${what}: end anchor before start`);
  return text.slice(text.lastIndexOf("\n", from) + 1, to);
}

function body(text, template) {
  const start = text.indexOf("{\n", once(text, `template ${template}(`, template)) + 2;
  return text.slice(start, text.indexOf("\n}\n", start) + 1);
}

const statements = (block) =>
  block
    .split("\n")
    .map((l) => l.trim())
    .filter((l) => l && !l.startsWith("//"));

function inputDecl(main, name) {
  const m = new RegExp(`^ *signal input ${name}(\\[[^\\]]*\\])?;$`, "m").exec(main);
  if (!m) throw new Error(`no input ${name}`);
  return `    signal input ${name}${m[1] ?? ""};\n`;
}

function coverage(split, main, cuts) {
  const covered = [...cuts.flatMap(statements), ...split.checks.flatMap(statements)];
  const left = statements(main).filter((s) => !s.startsWith("signal input "));
  const missing = left.filter((s) => !covered.includes(s));
  const twice = covered.filter((s, i) => covered.indexOf(s) !== i);
  if (missing.length || twice.length || covered.length !== left.length)
    throw new Error(
      `${split.template}: uncovered ${JSON.stringify(missing)}, twice ${JSON.stringify(twice)}`,
    );
}

function includes(text, src) {
  const from = join(ROOT, dirname(src));
  return text
    .split("\n")
    .filter((l) => l.startsWith("include "))
    .map((l) => l.replace(/"(\.\.?\/[^"]+)"/, (_, p) => `"${relative(join(ROOT, PICUS), join(from, p))}"`))
    .join("\n");
}

function render(split, name, piece, text, main) {
  let code = piece.chunks.map((c) => cut(main, c, name)).join("");
  for (const [from, to] of piece.renames ?? []) code = code.split(from).join(to);
  const extra = (piece.extraInputs ?? []).map((i) => `    signal input ${i};\n`).join("");
  const head = piece.inputs.map((i) => inputDecl(main, i)).join("") + extra;
  const outs = Object.entries(piece.outputs)
    .map(([o, e]) => `    signal output ${o};\n    ${o} <== ${e};\n`)
    .join("");
  const prelude = split.prelude.map((c) => cut(text, c, `${name} prelude`)).join("");
  return [
    `${/^pragma circom [^;]+;/m.exec(text)[0]}\n`,
    `// GENERATED by formal/circuits/split-main.mjs from ${split.src} (template ${split.template}). Do not edit.\n`,
    `${includes(text, split.src)}\n\n${prelude}`,
    `template P_${name}(${(split.params ?? []).join(", ")}) {\n${head}${code}${outs}}\n\n`,
    `component main = P_${name}(${(split.args ?? []).join(", ")});\n`,
  ].join("");
}

export function splitPieces() {
  const out = {};
  for (const split of SPLITS) {
    const text = readFileSync(join(ROOT, split.src), "utf8");
    const main = body(text, split.template);
    const cuts = Object.entries(split.pieces).flatMap(([n, p]) => p.chunks.map((c) => cut(main, c, n)));
    coverage(split, main, cuts);
    for (const [name, piece] of Object.entries(split.pieces))
      out[name] = render(split, name, piece, text, main);
  }
  return out;
}

export function writeSplitPieces(dir) {
  mkdirSync(dir, { recursive: true });
  const got = splitPieces();
  for (const [n, code] of Object.entries(got)) writeFileSync(join(dir, `${n}.circom`), code);
  return Object.keys(got);
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const [arg] = process.argv.slice(2);
  if (arg !== "--check") console.log(writeSplitPieces(arg).join(" "));
  else {
    const got = splitPieces();
    const stale = Object.keys(got).filter(
      (n) => readFileSync(join(ROOT, PICUS, `${n}.circom`), "utf8") !== got[n],
    );
    if (stale.length) {
      console.error(`stale split pieces: ${stale.join(", ")}`);
      process.exit(1);
    }
    console.log(`split pieces current: ${Object.keys(got).length}`);
  }
}
