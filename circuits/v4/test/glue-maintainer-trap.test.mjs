// GLUE / ARG-GLUE-2-SIX maintainer trap (D5).
// Fails when a file this argument reads changes, or when a cited line no longer holds the cited text.
// Caller sites are checked in curve-callers.test.mjs; this file re-checks them and pins hashes and lines.
//   node --test circuits/v4/test/glue-maintainer-trap.test.mjs

import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { readdirSync } from "node:fs";
import { relative } from "node:path";
import { curveCallers } from "./curve-callers.mjs";

const CIRCUITS = fileURLToPath(new URL("../..", import.meta.url));
const REPO = join(CIRCUITS, "..");
const ARGUMENT = [join(REPO, "formal/circuits/ARG-GLUE-2-SIX.md"), join(REPO, "formal/circuits/GLUE.md")];

// A file:line citation. CL/name and `CL name.circom` are circomlib. A bare name is the one circuit
// file of that name, preferring lib/ when a main wrapper repeats it.
const CITATION =
  /(?:circuits\/((?:v3|v4)\/[\w./-]+\.circom)|CL\s+([\w]+\.circom)|CL\/([\w]+)|(?<![\w/])([\w]+\.circom)):\d+/g;

export function resolveBare(name) {
  const hits = [];
  const walk = (dir) => {
    for (const d of readdirSync(dir, { withFileTypes: true })) {
      if (d.name === "node_modules") continue;
      const path = join(dir, d.name);
      if (d.isDirectory()) walk(path);
      else if (d.name === name) hits.push(relative(CIRCUITS, path));
    }
  };
  walk(CIRCUITS);
  if (hits.length === 0) {
    const vendored = join(CIRCUITS, "v3/node_modules/circomlib/circuits", name);
    try {
      readFileSync(vendored);
      return `circomlib/${name}`;
    } catch {
      throw new Error(`${name} resolves to nothing`);
    }
  }
  const lib = hits.filter((h) => h.includes("/lib/"));
  const chosen = lib.length === 1 ? lib : hits;
  if (chosen.length !== 1) throw new Error(`${name} resolves to ${hits.join(", ")}`);
  return chosen[0];
}

export function citedCircomFiles(docs = ARGUMENT) {
  const out = new Set();
  for (const doc of docs) {
    for (const m of readFileSync(doc, "utf8").matchAll(CITATION)) {
      if (m[1]) out.add(m[1]);
      else if (m[2]) out.add(`circomlib/${m[2]}`);
      else if (m[3]) out.add(`circomlib/${m[3]}.circom`);
      else out.add(resolveBare(m[4]));
    }
  }
  return [...out].sort();
}

export function unpinnedCitations(pins, docs = ARGUMENT) {
  return citedCircomFiles(docs).filter((rel) => !(rel in pins));
}

const SHA256 = {
  "v3/lib/ecdh_blind.circom": "760cb9f5754fe9863d002db62d5a1efae276641534199ccdaf84cc41982c7f88",
  "v3/lib/escalarmul_safe.circom": "8070816cffb69c0745f850dc41cb3458bebf5ff39f7137a25c67bba0aee25f7c",
  "v3/lib/fee_flat.circom": "6440226796219b1d5ef5d82ed00944c8fcf1da8583af50dc7aac2511eab008ea",
  "v3/lib/fee_lane.circom": "c0cbe5bb9fae94cf28b2ab63e1d482ed866543af383148309d96419229c5fd40",
  "circomlib/babyjub.circom": "fdd45cd3edd59621c203d478218c1a623a03acdd4d5be997208310bc72df61ce",
  "circomlib/montgomery.circom": "63692077f57f4467960b172830abbeb4dfafdc3744cde6863433cccea7f0f2bf",
  "circomlib/escalarmulfix.circom": "32c3f23c33d6325156ba42ebcd83cd75f944ccb5fb4db042ddb9bec987b2c7e6",
  "circomlib/bitify.circom": "688f121303a2dd0154ceeda8d2f53a9d2d26789d10a69a46acd534642725683e",
  "circomlib/comparators.circom": "fd0c7723ee56e1467df1861131157cbb108e156fe2d9ec64895c8e68de14db20",
  "circomlib/mux3.circom": "5fe2d242bf2482df1d75401d18399c4eac3e1d34d89622290c98f4aefa21dba4",
  "v3/deposit/deposit.circom": "b402b295ab55b05aad515e7a7c043aa842af8fd35bdb5500b68af2c4898d887c",
  "v3/joinsplit/js4.circom": "d075ab43cc605831ec7c502f5f2cae5f6ffb18c06718762eda7971bef679f499",
  "v3/lib/divrem.circom": "dc6f904838d3ed1a5069bc6b157d8639f84ebf9dc110a7c5dee79fee95781c42",
  "v3/lib/fee_flat.circom": "6440226796219b1d5ef5d82ed00944c8fcf1da8583af50dc7aac2511eab008ea",
  "v3/lib/lock.circom": "4eb5ffe86435cb41c087da113e142ac18998529291be00f76e2d9f6bc9c67825",
  "v3/loan_repay/loan_repay.circom": "5201e5d80587ae9d07ff4a314adc5b8119653314263add3cea229188108256ee",
  "v4/joinsplit/js4c.circom": "e626bd8ed92170f7949670cd348d0ed106fb529a45eaebad798a8eb1ea69c32a",
  "v4/lib/cap.circom": "5b58d7100158f31188904e26551170ccf9d87a0ed74dddd18663b9e3e79ead9b",
  "v4/lib/joinsplit_c.circom": "c88c17090d3b375d0a1a82bef220880c212616549dcf7d6fe78bc9b4ecb9cf77",
  "v4/lib/lock_v4.circom": "099640d9960c9e4f3f256c93b8d41501bb29bce0dc882a718df03755758d7515",
  "v4/loan_action/loan_action.circom": "ed816c1cd72d1e13157fac4e33765c4c04440263fcb6bbb206154d5f126aedeb",
  "v4/picus/babypbk.circom": "6d685dfe68ce89dc16e9bd33b6c4033ec63032d51c34b8503ef8ec4e43ca10fd",
  "v4/picus/ecdh.circom": "f2101b70f1368296bc535fc41b3d101d89ed2a89bc154522a1f1c7550e8b6fe3",
  "v4/picus/escmulsafe253.circom": "ea91457dca2d34cc180ad18357b87e77726bd7adbe248af437e051a089b92006",
  "v4/picus/feeflat.circom": "ef730eae085ad886a29caaf70eba15ef597fb3ca6e4ed863c50ce6969e724297",
  "v4/picus/segmul105.circom": "b1bca673b373d22e5e6b32716906e013c4ee897cc7053f177d87d6340ff0a4fd",
  "v4/picus/segmul148.circom": "bbc1953095ee65fdad45f59a1192925156fae23d120c25bb3587c63f96265d2c",
};

// file, 1-based line, text that line must contain. A shift or an edit of the cited constraint fails the test.
const LINES = [
  ["circomlib/montgomery.circom", 126, "var a = 168700;"],
  ["circomlib/montgomery.circom", 127, "var d = 168696;"],
  ["circomlib/montgomery.circom", 129, "var A = (2 * (a + d)) / (a - d);"],
  ["circomlib/montgomery.circom", 130, "var B = 4 / (a - d);"],
  ["circomlib/montgomery.circom", 137, "lamda <-- (3*x1_2 + 2*A*in[0] + 1 ) / (2*B*in[1]);"],
  ["circomlib/montgomery.circom", 138, "lamda * (2*B*in[1]) === (3*x1_2 + 2*A*in[0] + 1 );"],
  ["circomlib/montgomery.circom", 34, "out[0] <-- (1 + in[1]) / (1 - in[1]);"],
  ["circomlib/montgomery.circom", 38, "out[0] * (1-in[1]) === (1 + in[1]);"],
  ["circomlib/montgomery.circom", 102, "lamda <-- (in2[1] - in1[1]) / (in2[0] - in1[0]);"],
  ["circomlib/montgomery.circom", 103, "lamda * (in2[0] - in1[0]) === (in2[1] - in1[1]);"],
  ["circomlib/babyjub.circom", 45, "xout <-- (beta + gamma) / (1+ d*tau);"],
  ["circomlib/babyjub.circom", 46, "(1+ d*tau) * xout === (beta + gamma);"],
  ["circomlib/babyjub.circom", 96, "component pvkBits = Num2Bits(253);"],
  [
    "circomlib/escalarmulfix.circom",
    239,
    "var nsegments = (n-1)\\246 +1;       // 249 probably would work. But I'm not sure and for security I keep 246",
  ],
  ["circomlib/bitify.circom", 33, "out[i] * (out[i] -1 ) === 0;"],
  ["circomlib/bitify.circom", 38, "lc1 === in;"],
  ["circomlib/comparators.circom", 30, "inv <-- in!=0 ? 1/in : 0;"],
  ["circomlib/comparators.circom", 32, "out <== -in*inv +1;"],
  ["circomlib/comparators.circom", 33, "in*out === 0;"],
  ["v3/lib/escalarmul_safe.circom", 15, "var a = 168700;"],
  ["v3/lib/escalarmul_safe.circom", 30, "lamda * dx === dy;"],
  ["v3/lib/escalarmul_safe.circom", 36, "component dbl = MontgomeryDouble();"],
  ["v3/lib/escalarmul_safe.circom", 40, "out[0] <== addX + sameX.out * (dbl.out[0] - addX);"],
  ["v3/lib/escalarmul_safe.circom", 60, "component doubler = MontgomeryDouble();"],
  ["v3/lib/escalarmul_safe.circom", 149, "segments[s] = SegmentMulSafe(nseg);"],
  ["v3/lib/escalarmul_safe.circom", 157, "doublers[s - 1] = MontgomeryDouble();"],
  ["v3/lib/ecdh_blind.circom", 40, "nonzero.out === 0;"],
  ["v3/lib/ecdh_blind.circom", 42, "component on = BabyCheck();"],
  ["v3/lib/ecdh_blind.circom", 66, "d3.xout === pubX;"],
  ["v3/lib/ecdh_blind.circom", 67, "d3.yout === pubY;"],
  ["v3/lib/ecdh_blind.circom", 80, "component mul = EscalarMulSafe(253);"],
  ["v3/lib/fee_lane.circom", 61, "bpsLe.out === 1;"],
  ["v3/lib/fee_lane.circom", 64, "component div = DivRem(64);"],
  ["v3/lib/fee_lane.circom", 116, "feeCap.out === 1;"],
  ["v3/lib/fee_lane.circom", 118, "component ecdh = EcdhBlind();"],
  ["v3/lib/fee_lane.circom", 151, "commit.out === fee_commit;"],
  ["circomlib/mux3.circom", 21, "template MultiMux3(n) {"],
  ["circomlib/mux3.circom", 52, "out[i] <== ( a210[i] + a21[i] + a20[i] + a2[i] ) * s[2] +"],
  ["circomlib/mux3.circom", 53, "(  a10[i] +  a1[i] +  a0[i] +  a[i] );"],
];

function pathOf(rel) {
  if (rel.startsWith("circomlib/"))
    return join(CIRCUITS, "v3/node_modules/circomlib/circuits", rel.slice("circomlib/".length));
  return join(CIRCUITS, rel);
}

function sha256(rel) {
  return createHash("sha256")
    .update(readFileSync(pathOf(rel)))
    .digest("hex");
}

test("GLUE template files keep the pinned sha256", () => {
  for (const [rel, want] of Object.entries(SHA256)) assert.equal(sha256(rel), want, rel);
});

test("every circom file the argument cites by file:line is pinned", () => {
  assert.deepEqual(unpinnedCitations(SHA256), []);
  assert.ok(citedCircomFiles().includes("circomlib/mux3.circom"));
});

test("a cited file missing from the trap list is reported", () => {
  const pins = { ...SHA256 };
  delete pins["circomlib/mux3.circom"];
  assert.deepEqual(unpinnedCitations(pins), ["circomlib/mux3.circom"]);
});

test("cited lines still hold the text the argument uses", () => {
  for (const [rel, n, text] of LINES) {
    const got = readFileSync(pathOf(rel), "utf8").split("\n")[n - 1];
    assert.equal(got.trim(), text, `${rel}:${n}`);
  }
});

test("SegmentMulSafe and EscalarMulSafe still have only the two allowed callers", () => {
  assert.deepEqual(curveCallers(CIRCUITS).sort(), [
    "v3/lib/ecdh_blind.circom: component mul = EscalarMulSafe(253);",
    "v3/lib/escalarmul_safe.circom: segments[s] = SegmentMulSafe(nseg);",
  ]);
});
