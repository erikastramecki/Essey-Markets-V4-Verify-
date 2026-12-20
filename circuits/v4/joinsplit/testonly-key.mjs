// The record of the JS4C TEST-ONLY key: js4c.testonly.json and js4c.testonly.vkey.json beside this file.
//   node circuits/v4/joinsplit/testonly-key.mjs <key directory> <counts json> > circuits/v4/joinsplit/js4c.testonly.json
// The zkey, wasm and r1cs stay in the key directory, outside the repo; git holds their sha256.

import { createHash } from "node:crypto";
import { createRequire } from "node:module";
import { readFileSync, statSync } from "node:fs";
import { dirname, join, relative } from "node:path";
import { fileURLToPath } from "node:url";
import { vkToSuiBytes } from "../../../scripts/v3/spikes/to-sui.mjs";

const require = createRequire(import.meta.url);
const HERE = dirname(fileURLToPath(import.meta.url));
const CIRCUITS = join(HERE, "../..");
const LIB = join(CIRCUITS, "v3/node_modules");
const { blake2b } = require(join(LIB, "@noble/hashes/blake2.js"));

export const LABEL = "ESSEY V4 TESTNET TEST-ONLY — NOT A CEREMONY";
export const ENTRY = "v4/joinsplit/js4c.circom";
export const KIND_JS4C = 12;
export const KEY_FILES = {
  zkey: "js4c_final.zkey",
  vkey: "js4c.vkey.json",
  wasm: "js4c.wasm",
  r1cs: "js4c.r1cs",
};

export const sha256 = (bytes) => createHash("sha256").update(bytes).digest("hex");

/** sha256 of the entry file and of every file it includes, transitively; circomlib is the pinned 2.0.5 copy. */
export function sourcesOf(entry = ENTRY) {
  const seen = new Map();
  const nameOf = (file) => relative(file.startsWith(LIB) ? LIB : CIRCUITS, file);
  const walk = (file) => {
    if (seen.has(nameOf(file))) return;
    const src = readFileSync(file, "utf8");
    seen.set(nameOf(file), sha256(src));
    for (const [, inc] of src.matchAll(/^\s*include "([^"]+)";/gm))
      walk(inc.startsWith("circomlib/") ? join(LIB, inc) : join(dirname(file), inc));
  };
  walk(join(CIRCUITS, entry));
  return Object.fromEntries([...seen].sort(([a], [b]) => a.localeCompare(b)));
}

export function vkOf(vkey) {
  const bytes = vkToSuiBytes(vkey);
  return {
    nPublic: vkey.nPublic,
    suiBytesHex: Buffer.from(bytes).toString("hex"),
    blake2b256: Buffer.from(blake2b(bytes, { dkLen: 32 })).toString("hex"),
  };
}

function record(keyDir, counts) {
  const file = (name) => {
    const bytes = readFileSync(join(keyDir, name));
    return { file: name, bytes: statSync(join(keyDir, name)).size, sha256: sha256(bytes) };
  };
  const vkey = JSON.parse(readFileSync(join(keyDir, KEY_FILES.vkey), "utf8"));
  return {
    label: LABEL,
    ceremony: false,
    network: "testnet",
    kind: KIND_JS4C,
    entry: ENTRY,
    keyDir,
    ...counts,
    r1cs: file(KEY_FILES.r1cs),
    zkey: file(KEY_FILES.zkey),
    wasm: file(KEY_FILES.wasm),
    vkey: { ...file(KEY_FILES.vkey), ...vkOf(vkey) },
    sources: sourcesOf(),
  };
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const [keyDir, countsFile] = process.argv.slice(2);
  if (!keyDir || !countsFile) throw new Error("usage: testonly-key.mjs <key directory> <counts json>");
  if (!relative(join(CIRCUITS, ".."), keyDir).startsWith(".."))
    throw new Error("the key directory is inside the repo");
  const doc = record(keyDir, JSON.parse(readFileSync(countsFile, "utf8")));
  process.stdout.write(`${JSON.stringify(doc, null, 2)}\n`);
}
