// Reads each served V4 testnet pool's leaves and on-chain tree over read-only GraphQL, through the SDK's own
// `readPoolLog` (packages/sdk-v4/src/notes.ts) and `readObjects` (chain.ts), and writes them as Poseidon vectors.
// usage (repo root): node --import tsx formal/lean/poseidon/gen/fetch-pool-leaves.ts <out.json>
import { readFileSync, writeFileSync } from "node:fs";
import { graphql, readObjects, TESTNET_GRAPHQL } from "../../../../packages/sdk-v4/src/chain.ts";
import { readPoolLog } from "../../../../packages/sdk-v4/src/notes.ts";
import { parseV4Config } from "../../../../packages/sdk-v4/src/record.ts";

const [outPath] = process.argv.slice(2);
const RECORD = "deployments/essey-v4.testnet.json";
const config = parseV4Config(JSON.parse(readFileSync(RECORD, "utf8")));
const gql = graphql(fetch);

const pools = [];
for (const [name, pool] of Object.entries(config.pools)) {
  const log = await readPoolLog(gql, config, pool);
  const [obj] = await readObjects(gql, [pool.id]);
  const tree = obj.json.tree as Record<string, unknown>;
  pools.push({
    name,
    id: pool.id,
    leaves: log.leaves.map((l) => l.commitment.toString()),
    root: log.root.toString(),
    tree_levels: String(tree.levels),
    tree_zeros: (tree.zeros as unknown[]).map(String),
    tree_root_later_read: String(tree.root),
    tree_next_index_later_read: String(tree.next_index),
  });
}

const doc = {
  provenance: {
    source:
      "Live testnet V4 pools, read-only GraphQL " +
      TESTNET_GRAPHQL +
      ": leaves = legacy NewCommitment + PoolCommitment<T> events, root = Pool<T>.tree.root, both at one checkpoint " +
      "(packages/sdk-v4/src/notes.ts readPoolLog); zeros = Pool<T>.tree.zeros (a later read)",
    command: "node --import tsx formal/lean/poseidon/gen/fetch-pool-leaves.ts <out.json>",
    record: RECORD,
    read_at: new Date().toISOString(),
  },
  pools,
};
writeFileSync(outPath, JSON.stringify(doc, null, 1) + "\n");
console.log(pools.map((p) => `${p.name}: leaves=${p.leaves.length} levels=${p.tree_levels}`).join("\n"));
