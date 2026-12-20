// Localnet dry-run gas for the SP-07 entry stubs. No testnet.
import { execFileSync, spawnSync } from "node:child_process";
import { mkdirSync, readFileSync, writeFileSync, existsSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { toSuiBytes } from "./to-sui.mjs";

const REPO = join(dirname(fileURLToPath(import.meta.url)), "../../..");
const BUILD = join(REPO, "spikes/v3/SP-03/build");
const OUT = join(REPO, "spikes/v3/SP-07");
const SUI = process.env.SUI ?? "sui";
const CLIENT = process.env.SUI_CLIENT_CONFIG ?? "/tmp/essey-v3-spike/client.yaml";
const PKG = join(REPO, "move/v3/spikes");

function sui(args, opts = {}) {
  const r = spawnSync(SUI, ["client", "--client.config", CLIENT, ...args], {
    encoding: "utf8",
    maxBuffer: 64 * 1024 * 1024,
    ...opts,
  });
  if (r.status !== 0 && !opts.allowFail) {
    throw new Error(`sui ${args.join(" ")}\n${r.stdout}\n${r.stderr}`);
  }
  return `${r.stdout ?? ""}\n${r.stderr ?? ""}`;
}

function bytesOf(id) {
  const dir = join(BUILD, id);
  return toSuiBytes(
    JSON.parse(readFileSync(join(dir, "verification_key.json"), "utf8")),
    JSON.parse(readFileSync(join(dir, "proof.json"), "utf8")),
    JSON.parse(readFileSync(join(dir, "public.json"), "utf8")),
  );
}

function gasOf(text) {
  if (!/execution status: success/.test(text)) {
    throw new Error(`dry-run did not succeed:\n${text.slice(0, 1500)}`);
  }
  const grab = (label) => {
    const m = text.match(new RegExp(`${label}:\\s*([0-9]+)\\s*MIST`));
    if (!m) throw new Error(`missing ${label} in\n${text.slice(0, 1500)}`);
    return m[1];
  };
  return {
    computationCost: grab("Computation Cost"),
    storageCost: grab("Storage Cost"),
    storageRebate: grab("Storage Rebate"),
    nonRefundableStorageFee: grab("Non-refundable Storage Fee"),
  };
}

const map = {
  offer: "loan_offer",
  settle: "loan_settle",
  repay: "loan_repay",
  reclaim: "reclaim",
  open: "health_liq",
  coll_lock: "coll_lock",
  health_heartbeat: "health_liq",
  health_topup: "health_liq",
  health_liquidate: "health_liq",
  health_default: "health_liq",
  health_release: "health_liq",
  health_fault: "health_liq",
  bid: "lock_bid",
  finish: "sale_settle",
  sale_reclaim: "reclaim",
  pass_stub: "fee_lane",
  deposit: "deposit",
  transfer: "js4",
  settle_refi: "loan_refi",
  item_claim: "item_claim",
};

const packs = [
  { id: "ptb_open", calls: ["coll_lock", "open"], note: "CollLock + Health LIQ stand-in for OPEN (membership kind 30 is not in SP-03)" },
  { id: "ptb_repay_release", calls: ["repay", "health_release"], note: "E-46 repay + RELEASE in one PTB. RELEASE uses the LIQ-mode proof (same VK shape, 3 public inputs)" },
  { id: "ptb_offer", calls: ["offer", "pass_stub"], note: "offer + fee_lane stand-in for the membership verify" },
  { id: "ptb_bid", calls: ["bid", "pass_stub"], note: "bid + fee_lane stand-in for the membership verify" },
  { id: "ptb_settle", calls: ["settle", "pass_stub"], note: "settle + fee_lane stand-in for the membership verify" },
  { id: "ptb_five_verifies", calls: ["offer", "repay", "open", "deposit", "item_claim"], note: "five Groth16 verifies, no table inserts, to see whether computationCost scales past one verify" },
];

mkdirSync(OUT, { recursive: true });
const board = process.env.BOARD;
const pkg = process.env.PACKAGE;
if (!board || !pkg) {
  console.error("BOARD and PACKAGE env are required (shared board id and published package id)");
  process.exit(1);
}

const cache = {};
function hex(id) {
  if (!cache[id]) cache[id] = bytesOf(id);
  return cache[id];
}

const budget = process.env.GAS_BUDGET ?? "5000000000";
const rows = [];
for (const [fn, circuit] of Object.entries(map)) {
  const b = hex(circuit);
  const text = sui([
    "ptb", "--dry-run", "--gas-budget", budget,
    "--move-call", `${pkg}::gas::${fn}`, `@${board}`,
  ]);
  const gas = gasOf(text);
  rows.push({ fn, circuit, nPublic: b.nPublic, ...gas });
  console.log(fn, gas.computationCost, gas.storageCost);
}

const packed = [];
for (const pack of packs) {
  const args = ["ptb", "--dry-run", "--gas-budget", budget];
  for (const fn of pack.calls) {
    args.push("--move-call", `${pkg}::gas::${fn}`, `@${board}`);
  }
  const text = sui(args);
  const gas = gasOf(text);
  packed.push({ ...pack, ...gas });
  console.log(pack.id, gas.computationCost, gas.storageCost);
}

writeFileSync(join(OUT, "gas.json"), JSON.stringify({
  measuredAt: new Date().toISOString(),
  budget,
  packageId: pkg,
  board,
  rows,
  packed,
  notes: [
    "Health entries all verify the LIQ-mode skeleton (one VK). Mode-specific circuit differences are not separate proofs.",
    "pass_stub verifies fee_lane. Membership kind 30 is not in the SP-03 set.",
    "Table inserts are 32-byte dynamic fields, not loan objects and not a depth-20 Merkle update. Full object storage is unmeasured.",
    "Proof bytes are package constants (the PTB argument is only the board). Transaction-input gas for a relayed proof (~128 B proof + public inputs) is therefore not included; the groth16 verify itself is.",
  ],
}, null, 2));
console.log("wrote", join(OUT, "gas.json"));
