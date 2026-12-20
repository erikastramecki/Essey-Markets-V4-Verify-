// Prints the committed h_ctx_js2 vectors for move/v4/pool (stream 2 turns them into a Move test):
//   node circuits/v4/joinsplit/gen-move-kat.mjs > circuits/v4/joinsplit/h-ctx-js2.kat.json
// The first four cases are witnesses test/js4c.test.mjs runs through the circuit, so their h_ctx is the circuit's.

import { fileURLToPath } from "node:url";
import { R, loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { js4Cases } from "../../v3/joinsplit/ref.mjs";
import { ser } from "../../v3/test/kit.mjs";
import { NOW, PLAIN_R, agentSpend, ownerCase, world } from "./checks.mjs";
import { CTX_ROWS, T, TAG_TEXT, hCtx2, plainCapCt, plainOf } from "./ref.mjs";

const U64_MAX = (1n << 64n) - 1n;

export const KAT_CHECKS = {
  plain_transfer_fee0: "plain fixture: transfer_fee0",
  plain_withdraw_relayer_fee: "plain fixture: withdraw_relayer_fee",
  agent_spend: "agent: spend under the cap",
  owner_set: "owner: set, state seq 0, funds cpk",
};

export function kat(C) {
  const js4 = js4Cases(C);
  const plain = (name) => plainOf(C, js4[name], { now: NOW, capCt: plainCapCt(C, PLAIN_R) }).rows;
  const set = { flags: { stOut: 1n }, limits: world(C).limits, next: { winStart: 0n, total: 0n } };
  const edge = (v, now) => Object.fromEntries(CTX_ROWS.map((name) => [name, name === "now_s" ? now : v]));
  const rows = {
    plain_transfer_fee0: plain("transfer_fee0"),
    plain_withdraw_relayer_fee: plain("withdraw_relayer_fee"),
    agent_spend: agentSpend(C).rows,
    owner_set: ownerCase(C, set).rows,
    all_zero: edge(0n, 0n),
    all_max: edge(R - 1n, U64_MAX),
  };
  const cases = Object.fromEntries(
    Object.entries(rows).map(([name, r]) => [name, { rows: r, h_ctx: hCtx2(C, r) }]),
  );
  return ser({
    for: "the digest transfer2 folds in move/v4/pool (design M6, not built yet)",
    fold: "poseidon_bn254([DOM_JS2, ...rows])",
    tag: { text: TAG_TEXT.JS2, value: T.JS2 },
    rows: CTX_ROWS,
    cases,
  });
}

if (process.argv[1] === fileURLToPath(import.meta.url))
  process.stdout.write(`${JSON.stringify(kat(await loadCrypto()), null, 2)}\n`);
