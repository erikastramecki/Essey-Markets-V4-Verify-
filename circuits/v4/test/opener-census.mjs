// node circuits/v4/test/opener-census.mjs [repo]: I15, every leaf opening in every current V3 circuit
// (circuits/v3/manifest.testnet-dev.json) and in the V4 circuits, with the form its pk takes. Exit 1 on a FAIL.

import { existsSync, readFileSync } from "node:fs";
import { dirname, join, relative, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const HERE = dirname(fileURLToPath(import.meta.url));
const V4_ENTRIES = [
  "circuits/v4/loan_action/loan_action.circom",
  "circuits/v4/membership/membership_v4.circom",
];
const CONST = /^(?:[A-Z][A-Z0-9_]*\(\)|\d+)$/;

export function censusCircuits(repo) {
  const manifest = JSON.parse(readFileSync(join(repo, "circuits/v3/manifest.testnet-dev.json"), "utf8"));
  const v3 = Object.entries(manifest.circuits)
    .filter(([, c]) => c.status === "current")
    .map(([name, c]) => ({ name, entry: `circuits/v3/${c.entry}` }));
  return [
    ...v3,
    ...V4_ENTRIES.map((entry) => ({ name: entry.split("/").at(-1).replace(".circom", ""), entry })),
  ];
}

function sourcesOf(file, seen = new Map()) {
  if (seen.has(file)) return seen;
  const text = readFileSync(file, "utf8");
  seen.set(file, text);
  for (const [, inc] of text.matchAll(/^include "([^"]+)";/gm)) {
    const path = resolve(dirname(file), inc);
    if (!inc.startsWith("circomlib/") && existsSync(path)) sourcesOf(path, seen);
  }
  return seen;
}

function templatesOf(texts) {
  const out = new Map();
  for (const text of texts)
    for (const m of text.matchAll(/^template (\w+)\([^)]*\) \{\n/gm)) {
      let depth = 1;
      let i = m.index + m[0].length;
      for (; depth && i < text.length; i++) depth += text[i] === "{" ? 1 : text[i] === "}" ? -1 : 0;
      if (out.has(m[1])) throw new Error(`template ${m[1]} defined twice`);
      out.set(m[1], text.slice(m.index + m[0].length, i - 1));
    }
  return out;
}

const templateOf = (body, comp) => body.match(new RegExp(`\\b${comp}(?:\\[\\w+\\])?\\s*=\\s*(\\w+)\\(`))?.[1];
const wired = (body, comp, input) =>
  body.match(new RegExp(`\\b${comp}(?:\\[\\w+\\])?\\.${input.replace(/[[\]]/g, "\\$&")} <== ([^;]+);`))?.[1];

function reachable(templates, main) {
  const seen = new Set();
  const visit = (name) => {
    if (seen.has(name) || !templates.has(name)) return;
    seen.add(name);
    for (const [, t] of templates.get(name).matchAll(/=\s*(\w+)\(/g)) visit(t);
  };
  visit(main);
  return [...seen];
}

/** The pk form of one opening, or why it is refused. */
function formOf(templates, body, comp, tpl, output) {
  const inner = templates.get(tpl) ?? "";
  const tagged = (want) => wired(inner, "pk", "inputs[0]") === `${want}()`;
  if (tpl === "Note" && output === "out") {
    const pk = wired(body, comp, "pk")?.match(/^(\w+)(?:\[\w+\])?\.pk$/);
    return pk && templateOf(body, pk[1]) === "NotePk" ? "Note under NotePk = Poseidon1(sk)" : null;
  }
  if (tpl === "Lock5" && output === "lock")
    return tagged("DOM_LOCK") ? "Lock5, Poseidon5(DOM_LOCK, ...)" : null;
  if (tpl === "LockV4" && output === "lock")
    return tagged("DOM_V4LOCK") ? "LockV4, Poseidon5(DOM_V4LOCK, ...)" : null;
  if (tpl === "CollLockNote" && output === "note")
    return tagged("DOM_LOCK_COLL") ? "CollLockNote, Poseidon4(DOM_LOCK_COLL, ...)" : null;
  if (tpl === "ImtLeaf" && output === "out")
    return wired(inner, "h", "inputs[0]") === "DOM_V4IMT()"
      ? "spent IMT leaf, Poseidon4(DOM_V4IMT, ...)"
      : null;
  if (tpl === "StateLeaf" && output === "out")
    return wired(body, comp, "tag") === "DOM_ST()" ? "V4 state leaf, Poseidon14(DOM_ST, ...)" : null;
  return null;
}

function openingsIn(templates, name) {
  const body = templates.get(name);
  const merkle = [...body.matchAll(/\b(\w+)(?:\[\w+\])?\.leaf <== (\w+)(?:\[\w+\])?\.(\w+);/g)].map((m) => ({
    comp: m[2],
    output: m[3],
  }));
  const coll = [...body.matchAll(/\b(\w+)(?:\[\w+\])?\s*=\s*CollLockNote\(/g)].map((m) => ({
    comp: m[1],
    output: "note",
  }));
  return [...merkle, ...coll].map(({ comp, output }) => {
    const tpl = templateOf(body, comp);
    const form = formOf(templates, body, comp, tpl, output);
    return { template: name, opens: `${comp}.${output}`, of: tpl, form, ok: form !== null };
  });
}

/** Where a Poseidon5's output goes, when it is used as a leaf key: a Note pk, a Merkle leaf or a Poseidon3's pk slot. */
function keyUses(body, comp) {
  const uses = [
    ...body.matchAll(
      new RegExp(`\\b(\\w+)(?:\\[\\w+\\])?\\.(\\w+(?:\\[\\d+\\])?) <== ${comp}(?:\\[\\w+\\])?\\.out;`, "g"),
    ),
  ];
  const arity = (c) => body.match(new RegExp(`\\b${c}(?:\\[\\w+\\])?\\s*=\\s*Poseidon\\((\\d+)\\)`))?.[1];
  return uses
    .filter(
      ([, c, field]) => field === "pk" || field === "leaf" || (field === "inputs[1]" && arity(c) === "3"),
    )
    .map(([, c, field]) => `${c}.${field}`);
}

function poseidon5In(templates, name) {
  const body = templates.get(name);
  return [...body.matchAll(/\b(\w+)(?:\[\w+\])?\s*=\s*Poseidon\(5\)/g)].map((m) => {
    const first = (wired(body, m[1], "inputs[0]") ?? "").trim();
    const keyed = keyUses(body, m[1]);
    return { template: name, comp: m[1], first, keyed, ok: CONST.test(first) || keyed.length === 0 };
  });
}

export function census(repo = resolve(HERE, "../../..")) {
  return censusCircuits(repo).map(({ name, entry }) => {
    const sources = sourcesOf(join(repo, entry));
    const templates = templatesOf(sources.values());
    const main = sources.get(join(repo, entry)).match(/component main[^=]*=\s*(\w+)\(/)[1];
    const names = reachable(templates, main);
    return {
      name,
      entry,
      sources: [...sources.keys()].map((f) => relative(repo, f)),
      openings: names.flatMap((n) => openingsIn(templates, n)),
      poseidon5: names.flatMap((n) => poseidon5In(templates, n)),
    };
  });
}

export const failuresOf = (rows) =>
  rows.flatMap((r) => [
    ...r.openings
      .filter((o) => !o.ok)
      .map((o) => `${r.name}: ${o.template} opens ${o.opens} (${o.of}) in no allowed form`),
    ...r.poseidon5
      .filter((p) => !p.ok)
      .map((p) => `${r.name}: ${p.template}.${p.comp} Poseidon5 first input ${p.first}`),
  ]);

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const rows = census(process.argv[2] ? resolve(process.argv[2]) : undefined);
  for (const r of rows) {
    console.log(`${r.name} (${r.entry})`);
    for (const o of r.openings)
      console.log(`  ${o.ok ? "ok  " : "FAIL"} ${o.template}: ${o.opens} = ${o.of}: ${o.form}`);
    for (const p of r.poseidon5) {
      const use = CONST.test(p.first)
        ? "constant tag"
        : `free first input, keys ${p.keyed.join(", ") || "no leaf"}`;
      console.log(`  ${p.ok ? "ok  " : "FAIL"} ${p.template}.${p.comp} = Poseidon5(${p.first}, ...): ${use}`);
    }
  }
  const bad = failuresOf(rows);
  console.log(
    `${rows.length} circuits, ${rows.reduce((n, r) => n + r.openings.length, 0)} openings, ${bad.length} FAIL`,
  );
  process.exitCode = bad.length ? 1 : 0;
}
