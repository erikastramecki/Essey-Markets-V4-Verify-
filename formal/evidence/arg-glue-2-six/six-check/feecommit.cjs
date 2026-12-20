// fee_commit = Poseidon9(DOM_FEE, fee_bps, fee_min, fee_max, fee_pk, tX, tY, fee_salt, cfg_version) (fee_flat.circom:97-107)
// usage: node feecommit.cjs <circomlibjs dir> <input.json>...
const fs = require("fs");
const { buildPoseidon } = require(process.argv[2]);
(async () => {
  const P = await buildPoseidon();
  for (const f of process.argv.slice(3)) {
    const j = JSON.parse(fs.readFileSync(f));
    const ins = ["7310313283828213093", j.fee_bps, j.fee_min, j.fee_max, j.fee_pk, j.tX, j.tY, j.fee_salt, j.cfg_version];
    j.fee_commit = P.F.toString(P(ins.map(BigInt)));
    fs.writeFileSync(f, JSON.stringify(j));
  }
})();
