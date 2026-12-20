// node circuits/v4/server/old-v4-locks.mjs <events.json> <openings.json>: the pre-deploy gate for LockV4. Counts the
// old-format V4 locks (a V3 Lock5 leaf over a DOM_V4ROUND field, what loan_action built before lock_v4.circom) in each
// pool. Exit 1 while any is in a pool and unspent: reclaim it before V4 ships, the new circuit cannot open it.
//   events.json   {"<pool id>": {"commitments": [u256, ...], "nullifiers": [u256, ...]}}, from the pool's
//                 NewCommitment.commitment and NewNullifier.nullifier events (move/v3/pool/sources/pool.move:123, :129)
//   openings.json [{"loanKey", "round", "ownerPk", "ns", "amount", "b", "unlockS"}, ...], every V4 lock opening held
// A leaf is opaque on chain, so a lock whose opening is not listed cannot be found.

import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { lock5 } from "../../v3/ref/lock5.mjs";
import { lockV4, v4LockField } from "../loan_action/ref.mjs";

const big = (o) => Object.fromEntries(Object.entries(o).map(([k, v]) => [k, BigInt(v)]));

export async function oldFormatLocks(events, openings) {
  const rows = [];
  for (const raw of openings) {
    const o = big(raw);
    const opening = { ...o, field: await v4LockField(o.loanKey, o.round) };
    const [old, current] = [await lock5(opening), await lockV4(opening)];
    for (const [pool, ev] of Object.entries(events)) {
      const leaves = new Set(ev.commitments.map(String));
      const spent = new Set(ev.nullifiers.map(String));
      if (leaves.has(String(old.lock)))
        rows.push({
          pool,
          loanKey: o.loanKey,
          round: o.round,
          leaf: old.lock,
          spent: spent.has(String(old.N)),
        });
      if (leaves.has(String(current.lock)))
        rows.push({ pool, loanKey: o.loanKey, round: o.round, current: true });
    }
  }
  return {
    old: rows.filter((r) => !r.current),
    unspent: rows.filter((r) => !r.current && !r.spent),
    current: rows.filter((r) => r.current).length,
  };
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const [eventsFile, openingsFile] = process.argv.slice(2);
  const events = JSON.parse(readFileSync(eventsFile, "utf8"));
  const openings = JSON.parse(readFileSync(openingsFile, "utf8"));
  const { old, unspent, current } = await oldFormatLocks(events, openings);
  for (const r of old)
    console.log(`${r.spent ? "spent " : "UNSPENT"} pool=${r.pool} loanKey=${r.loanKey} round=${r.round}`);
  console.log(
    `${Object.keys(events).length} pools, ${openings.length} openings: ${old.length} old-format, ${unspent.length} unspent, ${current} LockV4`,
  );
  process.exitCode = unspent.length ? 1 : 0;
}
