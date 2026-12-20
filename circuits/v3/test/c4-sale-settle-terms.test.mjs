// Red evidence for hCtx and hOut: zeroing one term must move exactly that digest.

import { join } from "node:path";
import { before, describe, test } from "node:test";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { SALE, assertTermsMove } from "../sale_settle/harness.mjs";
import { FLAT, saleInput, saleRow } from "../sale_settle/ref.mjs";
import { BUILD, compile } from "./kit.mjs";

describe("C4 SaleSettle(20) digest terms", { timeout: 900_000 }, () => {
  let C;
  let built;
  let on;

  before(async () => {
    C = await loadCrypto();
    built = compile(SALE, join(BUILD, "sale-settle"));
    on = saleInput(C, { ...FLAT, price: 270n });
  });

  test("every hCtx and hOut term moves its digest and nothing else", async () => {
    const terms = [
      ["hCtx", "hc.inputs[0] <== VERSION();"],
      ["hCtx", "hc.inputs[1] <== posted.out;"],
      ["hCtx", "hc.inputs[2] <== sellerC.out;"],
      ["hCtx", "hc.inputs[3] <== fee_commit;"],
      ["hCtx", "hc.inputs[4] <== roomField;"],
      ["hCtx", "hc.inputs[5] <== relayerField;"],
      ["hCtx", "hc.inputs[6] <== relayer_fee;", "hc.inputs[6] <== relayer_fee + 1;"],
      ["hCtx", "hc.inputs[7] <== encHash;"],
      ["hOut", "ho.inputs[0] <== sellerOut.out;"],
      ["hOut", "ho.inputs[1] <== lane.fee_note;"],
      ["hOut", "ho.inputs[2] <== changeNote.out;"],
      ["hOut", "ho.inputs[3] <== claimW.out;"],
      ["hOut", "ho.inputs[4] <== pad.out;"],
      ["hOut", "ho.inputs[5] <== lane.ephX;"],
      ["hOut", "ho.inputs[6] <== lane.ephY;"],
      ["hOut", "ho.inputs[7] <== lane.fee_ct;"],
    ];
    await assertTermsMove(built, on, saleRow(C, on), terms);
  });
});
