// Writes a Move test module that prints sui::poseidon::poseidon_bn254 for 80 chosen inputs (lengths 1..16) and
// calls it on 5 aborting inputs, plus inputs.json listing them in the same order. The printed values, run with
// `sui move test`, are the Sui-native vectors in ../vectors/native.json.
// usage: node gen-native-inputs.mjs <out vectors.move> <out inputs.json>
import { createHash } from "node:crypto";
import { writeFileSync } from "node:fs";

const [movePath, jsonPath] = process.argv.slice(2);
const r = 21888242871839275222246405745257275088548364400416034343698204186575808495617n;
const rnd = (tag) => BigInt("0x" + createHash("sha256").update(tag).digest("hex")) % r;

const cases = [];
for (let n = 1; n <= 16; n++) {
  cases.push({ name: `zeros_${n}`, inputs: Array(n).fill(0n) });
  cases.push({ name: `ascending_${n}`, inputs: Array.from({ length: n }, (_, i) => BigInt(i + 1)) });
  cases.push({ name: `rminus1_${n}`, inputs: Array(n).fill(r - 1n) });
  cases.push({
    name: `random_${n}`,
    inputs: Array.from({ length: n }, (_, i) => rnd(`essey-p4-poseidon-${n}-${i}`)),
  });
  cases.push({
    name: `mixed_${n}`,
    inputs: Array.from({ length: n }, (_, i) => [0n, 1n, r - 1n, 2n ** 128n, rnd(`m${n}${i}`)][i % 5]),
  });
}
const aborts = [
  { name: "empty", inputs: [] },
  { name: "seventeen", inputs: Array(17).fill(1n) },
  { name: "equals_r", inputs: [r] },
  { name: "second_equals_r", inputs: [1n, r] },
  { name: "max_u256", inputs: [2n ** 256n - 1n] },
];

const vec = (xs) => `vector[${xs.map((x) => x + "u256").join(", ")}]`;
let src =
  "#[test_only]\nmodule poseidon_vectors::vectors;\nuse sui::poseidon::poseidon_bn254;\nuse std::debug::print;\n\n";
src += "#[test]\nfun all_ok() {\n";
for (const c of cases) src += `    print(&poseidon_bn254(&${vec(c.inputs)}));\n`;
src += "}\n";
for (const a of aborts)
  src += `\n#[test]\nfun abort_${a.name}() {\n    print(&poseidon_bn254(&${vec(a.inputs)}));\n}\n`;

writeFileSync(movePath, src);
writeFileSync(
  jsonPath,
  JSON.stringify({ cases, aborts }, (_, v) => (typeof v === "bigint" ? v.toString() : v), 1),
);
console.log(`cases=${cases.length} aborts=${aborts.length}`);
