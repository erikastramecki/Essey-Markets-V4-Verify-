import { blake2b } from "@noble/hashes/blake2.js";
import { spawnSync } from "node:child_process";
import { createHash, randomBytes } from "node:crypto";
import {
  chmodSync,
  existsSync,
  lstatSync,
  mkdirSync,
  readFileSync,
  readdirSync,
  realpathSync,
  renameSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { basename, dirname, join, resolve, sep } from "node:path";
import { fileURLToPath } from "node:url";
import { vkToSuiBytes } from "../../scripts/v3/spikes/to-sui.mjs";

export const MANIFEST_KEY_ENV = "ESSEY_V3_MANIFEST_KEY_DIR";

const CIR = dirname(fileURLToPath(import.meta.url));
const REPO = resolve(CIR, "../..");
const MANIFEST = join(CIR, "manifest.testnet-dev.json");
const SNARKJS = join(CIR, "node_modules/.bin/snarkjs");

const sha256File = (path) => createHash("sha256").update(readFileSync(path)).digest("hex");
const inside = (path, dir) => path === dir || path.startsWith(dir + sep);

/** `path` with every symlink followed; a part that does not exist yet stays as written. */
function real(path) {
  const full = resolve(path);
  if (existsSync(full)) return realpathSync(full);
  const parent = dirname(full);
  return parent === full ? full : join(real(parent), basename(full));
}

/** The manifest key directory a generator was pointed at, or undefined: the generator's own dev key. */
export function manifestKeyDir(ownKeyEnv, env = process.env, repo = REPO) {
  if (!env[MANIFEST_KEY_ENV]) return undefined;
  const both = ownKeyEnv.filter((name) => env[name]);
  if (both.length > 0) throw new Error(`refused: ${MANIFEST_KEY_ENV} and ${both.join(", ")} are both set`);
  const dir = real(env[MANIFEST_KEY_ENV]);
  if (inside(dir, real(repo))) throw new Error(`refused: ${MANIFEST_KEY_ENV} is inside the repository`);
  return dir;
}

function exportVkWithSnarkjs(zkey, vkeyPath) {
  const r = spawnSync(SNARKJS, ["zkey", "export", "verificationkey", zkey, vkeyPath], { encoding: "utf8" });
  if (r.status !== 0) throw new Error(`snarkjs zkey export\n${r.stdout}\n${r.stderr}`.slice(-4000));
}

/** C4. The key of ceremony-keys.ts for `name`, checked against its manifest row; the key directory is only read. */
export function manifestKey(
  name,
  built,
  keyDir,
  { manifest = MANIFEST, exportVk = exportVkWithSnarkjs } = {},
) {
  const row = JSON.parse(readFileSync(manifest, "utf8")).circuits[name];
  if (!row) throw new Error(`refused: the manifest has no row for ${name}`);
  const r1csSha256 = sha256File(built.r1cs);
  if (r1csSha256 !== row.r1csSha256)
    throw new Error(
      `refused: ${name} compiles to r1cs ${r1csSha256}, the manifest key is for ${row.r1csSha256}`,
    );
  const zkey = join(keyDir, `${name}_final.zkey`);
  if (!existsSync(zkey)) throw new Error(`refused: ${zkey} is missing, and this mode makes no key`);
  const vkeyPath = join(real(built.dir), `${name}.manifest-vk.json`);
  if (inside(vkeyPath, real(keyDir))) throw new Error(`refused: ${built.dir} is inside the key directory`);
  if (lstatSync(vkeyPath, { throwIfNoEntry: false })?.isSymbolicLink())
    throw new Error(`refused: ${vkeyPath} is a symlink`);
  exportVk(zkey, vkeyPath);
  const vkBytes = vkToSuiBytes(JSON.parse(readFileSync(vkeyPath, "utf8")));
  const vkHash = Buffer.from(blake2b(vkBytes, { dkLen: 32 })).toString("hex");
  if (vkHash !== row.vkBytesBlake2b256)
    throw new Error(`refused: ${zkey} holds key ${vkHash}, the manifest row says ${row.vkBytesBlake2b256}`);
  return { zkey, vkeyPath };
}

/**
 * Whether a generator must make its own dev key in `keyDir`. ceremony-keys.ts writes no r1cs pin, so a
 * key without one is a manifest key and its directory is never written (C7-r2 Q4).
 */
export function devKeyIsStale(keyDir, name, r1csHash) {
  const files = existsSync(keyDir) ? readdirSync(keyDir) : [];
  const pinOf = (circuit) => `${circuit}.r1cs.sha256`;
  const pinned = files.includes(pinOf(name)) && readFileSync(join(keyDir, pinOf(name)), "utf8").trim();
  if (files.includes(`${name}_final.zkey`) && pinned === r1csHash) return false;
  const foreign = files.find((f) => f.endsWith("_final.zkey") && !files.includes(pinOf(f.slice(0, -11))));
  if (foreign)
    throw new Error(
      `refused: ${foreign} in ${keyDir} has no r1cs pin; set ${MANIFEST_KEY_ENV} to use that key`,
    );
  return true;
}

/**
 * Makes the TEST-ONLY dev key of `name` in `keyDir`. The pin is written before the key gets its final
 * name, so a run killed at any step leaves a directory the next run re-keys, never one it refuses.
 */
export function makeDevKey(keyDir, name, { r1cs, r1csHash, ptau, vkeyPath, label }, snarkjs) {
  mkdirSync(keyDir, { recursive: true });
  chmodSync(keyDir, 0o700);
  const zkey0 = join(keyDir, `${name}_0000.zkey`);
  const next = join(keyDir, `${name}_next.zkey`);
  const final = join(keyDir, `${name}_final.zkey`);
  snarkjs(["groth16", "setup", r1cs, ptau, zkey0]);
  snarkjs(["zkey", "contribute", zkey0, next, `--name=${label}`, `-e=${randomBytes(32).toString("hex")}`]);
  snarkjs(["zkey", "export", "verificationkey", next, vkeyPath]);
  rmSync(final, { force: true });
  writeFileSync(join(keyDir, `${name}.r1cs.sha256`), `${r1csHash}\n`);
  renameSync(next, final);
}
