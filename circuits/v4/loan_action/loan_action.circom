pragma circom 2.1.6;

include "../../v3/lib/domains.circom";
include "../../v3/lib/domains_z1.circom";
include "../../v3/lib/ecdh_blind.circom";
include "../../v3/lib/fee_flat.circom";
include "../../v3/lib/interest.circom";
include "../../v3/lib/joinsplit.circom";
include "../../v3/lib/note.circom";
include "../../v3/lib/pad.circom";
include "../../v3/lib/range.circom";
include "../../v3/lib/terms2.circom";
include "../../v3/lib/value.circom";
include "../lib/domains_v4.circom";
include "../lib/health_parts.circom";
include "../lib/lock_v4.circom";
include "../lib/spent_imt.circom";
include "../lib/state_v4.circom";
include "circomlib/circuits/bitify.circom";
include "circomlib/circuits/comparators.circom";
include "circomlib/circuits/poseidon.circom";

// V4-2: one proof for every loan action. NOT keyed. The action is the private input `act`.
//
// Public (8, Sui's Groth16 cap): stNull, stLeaf, hA, hB, hDel, hCtx, stRoot, imtRoot.
//   stNull  hasOld: Poseidon3(DOM_STNULL, stKey, oldLeaf), KEEPER_READ under DOM_V4KRNULL instead, so a read never
//           shows the nullifier that later spends the leaf (2026-12-05-B §2 item 12). OPEN:
//           Poseidon3(DOM_STOPEN, loanKey, 0). NOOP, RECLAIM: Poseidon3(DOM_STDUMMY, seed, 0).
//   stLeaf  the new state leaf (NOOP, RECLAIM, FAULT: a DOM_STPAD filler). KEEPER_READ: the old leaf, which the Seal
//           policy looks up.
//   hA      Poseidon8(DOM_V4L, root, n0, n1, leaf0..3) of pool A: pool L's rows when dir = 1, pool C's when dir = 0
//   hB      Poseidon8(DOM_V4C, root, n0, n1, leaf0..3) of pool B: the other pool's rows
//   hDel    Poseidon16(DOM_V4D, ephX, ephY, fee_ct, e1x, e1y, e2x, e2y, ct1, …, ct8)
//   hCtx    Poseidon12(DOM_V4CTX2, hDirAB, hDirBA, now_s, gridStart_s, extHash, relayerField, kX, kY, h1, faultRoot,
//                      AGENT_LIMITS_DIGEST_ON_HOLD)
//   hDir  = Poseidon5(DOM_V4DIR, venue, hPx, hMarket, ltvNow) of the loan's market; dir = 0 opens it as hDirAB (the
//           market lending B against A), dir = 1 as hDirBA. Move's `act_pair` folds both markets of a coin pair, so its
//           call names no direction; Move's one-market entries fold 0 as hDirAB, which takes dir = 1.
//   hPx   = Poseidon8(DOM_V4PX, pDown, pUpSpot, pUpEma, floorPub[0], floorPub[1], floorPub[2], expo)
//   h1    = the digest of the keeper's inner ciphertext c1 = (e3x, e3y, kct[0..31]) (section 17):
//           Poseidon16(DOM_V4K, e3x, e3y, kct[0..12]), then Poseidon16(., kct[13..27]), then Poseidon5(., kct[28..31])
// c1 is private (2026-12-05 §2.2 (W)): the SDK Seal-encrypts it and Move stores that outer layer with h1, so the
// keeper key alone reads nothing. move/v4/loan/sources/digests.move rebuilds hL, hC, hDel, hCtx; Move supplies
// (kX, kY), h1 and every byte behind extHash. They do not fold `act`: Move would have to be told the action. Every hash
// that one action class reads folds `act` (design default D-M13); the keeper delivery is read for every class and
// does not.
//
//   0 NOOP          1 OPEN         2 SETTLE        3 REPAY         4 RELEASE       5 HEARTBEAT
//   6 TOPUP         7 LIQUIDATE    8 DEFAULT       9 REFI_OPEN    10 REFI_SETTLE  11 REFI_CANCEL
//  12 CANCEL       13 RECLAIM_COLL 14 RECLAIM     15 KEEPER_READ  16 FAULT
//
// The keeper opening is proved, but its Seal outer layer is the writer's (move/v4/loan/sources/outer.move). FAULT is
// V3's `liquidation::fault_liquidate` for a leaf whose outer layer was proved faulty: the lender's whole lock less the
// liquidation keeper fee, fee 0, state DEFAULTED, proved by the current lender from the deliveries of section 14,
// which let it rebuild every live leaf (2026-12-05-B §2 item 11). Since P2.1 it is an ordinary action: the old
// leaf stays private and is shown in the book's fault tree under faultRoot, which Move folds into hCtx. Acts 17 and
// 18 are reserved for the sale family (V4-5); N_ACT is the only width to change.
// Loan states (../../../move/v3/loan/sources/loan.move:19-27, transitions :438-445): 1 BIDDING, 2 ACTIVE, 3 REPAID, 4 LIQUIDATED,
// 5 DEFAULTED, 6 CLOSED, 7 CANCELLED, 8 REFI_BIDDING.
template LoanAction(levels) {
    signal input act;

    // Old state opening. A free witness for OPEN, NOOP and RECLAIM, which open no state.
    signal input venue;
    signal input loanKey;
    signal input borrowerPk;
    signal input stKey;
    signal input st;
    signal input round;
    signal input nonce;
    signal input ltv_bps;
    signal input termsCommit;
    signal input collNote;
    signal input reqCommit;
    signal input close_s;
    signal input settle_by_s;
    signal input floor_price;
    signal input floor_expo;
    signal input hb_expiry_s;
    signal input hb_at_s;
    signal input locked;
    signal input feeCommitL;
    signal input cfgVerL;
    signal input feeCommitC;
    signal input cfgVerC;
    signal input liq_bps;
    signal input bonus_bps;
    signal input keeper_liq_bps;
    signal input keeper_default_bps;
    signal input c_dec;
    signal input l_dec;
    signal input hb_gap_s;
    signal input stIndex;
    signal input stPath[levels];
    signal input stRoot;
    signal input dummySeedSt;
    signal input stKeyNew;

    // Context Move rebuilds into hCtx.
    signal input now_s;
    signal input gridStart_s;
    signal input pDown;
    signal input pUpSpot;
    signal input pUpEma;
    signal input floorPub[3];
    signal input expo;
    signal input hMarket;
    signal input ltvNow;
    signal input extHash;
    signal input relayerField;
    signal input dir;
    signal input hDirOther;
    signal input faultRoot;
    signal input faultIndex;
    signal input faultPath[levels];

    signal input rootL;
    signal input rootC;
    signal input dummySeed[4];
    signal input outPk[8];
    signal input outBlind[8];

    // The 2-input spend: REPAY in pool L, OPEN and TOPUP in pool C, two zero notes elsewhere.
    signal input inAmount[2];
    signal input inPrivateKey[2];
    signal input inBlinding[2];
    signal input inPathIndices[2];
    signal input inPathElements[2][levels];
    signal input jsNull[2];
    signal input cAmt;

    // The LockV4 leaf: the lender's offer (SETTLE, REFI_SETTLE) or the caller's own lock (RECLAIM), whose loan and round
    // are these, not loanKey and round, which the keeper delivery carries.
    signal input reclaimKey;
    signal input reclaimRound;
    signal input lockAmt;
    signal input ns;
    signal input lockB;
    signal input unlock_s;
    signal input lockIndex;
    signal input lockPath[levels];
    signal input lenderPkNew;
    signal input encX;
    signal input encY;

    signal input authSk;

    signal input principal;
    signal input max_rate_bps;
    signal input term_ms;
    signal input salt_req;
    signal input q_term;
    signal input r_term;
    signal input q_intr;
    signal input r_intr;
    signal input reqNew;
    signal input kWin;

    signal input collAmt;
    signal input collBlind;

    signal input owed;
    signal input maturity_s;
    signal input lenderPk;
    signal input hRest;
    signal input principalOld;
    signal input rateOld;
    signal input encXOld;
    signal input encYOld;
    signal input saltOld;

    signal input addAmt;
    signal input expQ;
    signal input hbK;
    signal input q_spot;
    signal input r_spot;
    signal input q_ema;
    signal input r_ema;
    signal input q_target;
    signal input r_target;
    signal input q_seize;
    signal input r_seize;
    signal input q_kf;
    signal input r_kf;

    signal input fee_bps;
    signal input fee_min;
    signal input fee_max;
    signal input fee_pk;
    signal input tX;
    signal input tY;
    signal input fee_salt;
    signal input eph;

    signal input e1;
    signal input e2;
    signal input fill[8];

    // The keeper's delivery point, fixed by Move (move/v4/loan/sources/keeper_key.move), and this action's scalar.
    signal input kX;
    signal input kY;
    signal input e3;

    signal output stNull;
    signal output stLeaf;
    signal output hA;
    signal output hB;
    signal output hDel;
    signal output hCtx;

    // =====================================================================================================
    // 1. Selector. Each s[i] is an IsEqual output, so boolean, and they sum to 1: exactly one action.
    // =====================================================================================================
    var N_ACT = 17;
    component is[N_ACT];
    signal s[N_ACT];
    var selSum = 0;
    for (var i = 0; i < N_ACT; i++) {
        is[i] = IsEqual();
        is[i].in[0] <== act;
        is[i].in[1] <== i;
        s[i] <== is[i].out;
        selSum += s[i];
    }
    selSum === 1;

    var sNOOP = s[0];
    var sOPEN = s[1];
    var sSETTLE = s[2];
    var sREPAY = s[3];
    var sRELEASE = s[4];
    var sHB = s[5];
    var sTOPUP = s[6];
    var sLIQ = s[7];
    var sDEF = s[8];
    var sREFI_OPEN = s[9];
    var sREFI_SETTLE = s[10];
    var sREFI_CANCEL = s[11];
    var sCANCEL = s[12];
    var sRECLAIM_COLL = s[13];
    var sRECLAIM = s[14];
    var sKREAD = s[15];
    var sFAULT = s[16];

    // Each group is a sum of distinct selectors, so 0 or 1. A selector must never sit in two groups that are added.
    var noLoan = sNOOP + sRECLAIM;
    var hasOld = 1 - sOPEN - noLoan;
    var lockLoan = sSETTLE + sREFI_SETTLE;
    var lockOn = lockLoan + sRECLAIM;
    var laneL = lockOn + sREPAY;
    var jsC = sOPEN + sTOPUP;
    var sREL = sRELEASE + sRECLAIM_COLL;
    var priced = sLIQ + sDEF;
    var seizing = priced + sFAULT;
    var keeping = sHB + sTOPUP + sREL;
    var unlockers = sREL + seizing;
    var needRest = sTOPUP + sREPAY + sREFI_SETTLE;
    var toStored = needRest + sREFI_OPEN;
    var showOld = sKREAD;
    // Every action whose new leaf is ACTIVE or REFI_BIDDING opens the stored terms and collateral, so the keeper
    // delivery of section 17 carries openings the proof has checked.
    var refiRound = sREFI_OPEN + sREFI_CANCEL;
    var useOldTerms = sREPAY + sHB + sTOPUP + seizing + sREFI_SETTLE + refiRound;
    var useColl = lockLoan + sHB + sTOPUP + unlockers + refiRound;
    var newRound = sOPEN + sREFI_OPEN;
    var clearRound = lockLoan + sCANCEL + sREFI_CANCEL + sREPAY + seizing;
    var keepRound = 1 - newRound - clearRound;
    var openish = sOPEN + lockLoan;

    // The unpriced lane (move/v4/loan/sources/action.move `act_unpriced`) folds a zero price into hCtx; a priced call
    // never does, its pUpSpot being at or above a positive spot (market.move `in_up_window`, price.move 45_003). Every
    // action that reads a price is refused there, and REFI_OPEN and REFI_CANCEL with them (2026-12-06 §2).
    var needsPrice = sOPEN + sSETTLE + sREFI_SETTLE + sLIQ + sDEF + sHB + sKREAD + sREFI_OPEN + sREFI_CANCEL;
    component noPrice = IsZero();
    noPrice.in <== pUpSpot;
    needsPrice * noPrice.out === 0;

    // =====================================================================================================
    // 2. Ranges on everything a comparator reads. Old-state values are ranged where they are read, so no
    //    comparator trusts an earlier proof's range.
    // =====================================================================================================
    component nowR = Range(64);
    nowR.in <== now_s;
    component gridR = Range(64);
    gridR.in <== gridStart_s;
    component closeR = Range(64);
    closeR.in <== close_s;
    component settleByR = Range(64);
    settleByR.in <== settle_by_s;
    component hbExpR = Range(64);
    hbExpR.in <== hb_expiry_s;
    component hbAtR = Range(64);
    hbAtR.in <== hb_at_s;
    component floorR = Range(64);
    floorR.in <== floor_price;
    component gapR = Num2Bits(32);
    gapR.in <== hb_gap_s;
    component pDownR = Range(64);
    pDownR.in <== pDown;
    component pUpSpotR = Range(64);
    pUpSpotR.in <== pUpSpot;
    component pUpEmaR = Range(64);
    pUpEmaR.in <== pUpEma;
    component floorPubR[3];
    for (var i = 0; i < 3; i++) {
        floorPubR[i] = Range(64);
        floorPubR[i].in <== floorPub[i];
    }
    component addR = Range(64);
    addR.in <== addAmt;
    component ltvOldR = Bps10k();
    ltvOldR.in <== ltv_bps;
    component ltvNowR = Bps10k();
    ltvNowR.in <== ltvNow;
    component liqR = Bps10k();
    liqR.in <== liq_bps;
    component bonusR = Bps10k();
    bonusR.in <== bonus_bps;
    component keeperLiqR = Bps10k();
    keeperLiqR.in <== keeper_liq_bps;
    component keeperDefR = Bps10k();
    keeperDefR.in <== keeper_default_bps;
    locked * (1 - locked) === 0;

    // =====================================================================================================
    // 3. Old state: leaf, membership in the state tree, nullifier.
    // =====================================================================================================
    component cfg = StateCfg();
    cfg.feeCommitL <== feeCommitL;
    cfg.cfgVerL <== cfgVerL;
    cfg.feeCommitC <== feeCommitC;
    cfg.cfgVerC <== cfgVerC;
    cfg.liq_bps <== liq_bps;
    cfg.bonus_bps <== bonus_bps;
    cfg.keeper_liq_bps <== keeper_liq_bps;
    cfg.keeper_default_bps <== keeper_default_bps;
    cfg.c_dec <== c_dec;
    cfg.l_dec <== l_dec;
    cfg.hb_gap_s <== hb_gap_s;
    // OPEN snapshots the live market. RECLAIM has no loan and pays its bond under the live config.
    (sOPEN + sRECLAIM) * (cfg.out - hMarket) === 0;

    component oldRound = StateRound();
    oldRound.reqCommit <== reqCommit;
    oldRound.close_s <== close_s;
    oldRound.settle_by_s <== settle_by_s;
    component oldCover = StateCover();
    oldCover.floor_price <== floor_price;
    oldCover.floor_expo <== floor_expo;
    oldCover.hb_expiry_s <== hb_expiry_s;
    oldCover.hb_at_s <== hb_at_s;
    oldCover.locked <== locked;
    component oldLeaf = StateLeaf();
    oldLeaf.tag <== DOM_ST();
    oldLeaf.venue <== venue;
    oldLeaf.loanKey <== loanKey;
    oldLeaf.borrowerPk <== borrowerPk;
    oldLeaf.stKey <== stKey;
    oldLeaf.state <== st;
    oldLeaf.round <== round;
    oldLeaf.nonce <== nonce;
    oldLeaf.ltv_bps <== ltv_bps;
    oldLeaf.termsCommit <== termsCommit;
    oldLeaf.collNote <== collNote;
    oldLeaf.hRound <== oldRound.out;
    oldLeaf.hCover <== oldCover.out;
    oldLeaf.hCfg <== cfg.out;

    component stTree = MerkleProof(levels);
    stTree.leaf <== oldLeaf.out;
    stTree.pathIndices <== stIndex;
    for (var i = 0; i < levels; i++) stTree.pathElements[i] <== stPath[i];
    component stRootOk = ForceEqualIfEnabled();
    stRootOk.enabled <== hasOld;
    stRootOk.in[0] <== stRoot;
    stRootOk.in[1] <== stTree.root;

    // FAULT's old leaf is one outer::prove_fault marked: a leaf of the book's fault tree under the root Move folds.
    component faultTree = MerkleProof(levels);
    faultTree.leaf <== oldLeaf.out;
    faultTree.pathIndices <== faultIndex;
    for (var i = 0; i < levels; i++) faultTree.pathElements[i] <== faultPath[i];
    component faultRootOk = ForceEqualIfEnabled();
    faultRootOk.enabled <== sFAULT;
    faultRootOk.in[0] <== faultRoot;
    faultRootOk.in[1] <== faultTree.root;

    signal nullKeyA <== hasOld * stKey;
    signal nullKeyB <== sOPEN * loanKey;
    signal nullKeyC <== noLoan * dummySeedSt;
    signal nullLeaf <== hasOld * oldLeaf.out;
    component stN = Poseidon(3);
    stN.inputs[0] <== hasOld * DOM_STNULL() + sKREAD * (DOM_V4KRNULL() - DOM_STNULL()) + sOPEN * DOM_STOPEN()
        + noLoan * DOM_STDUMMY();
    stN.inputs[1] <== nullKeyA + nullKeyB + nullKeyC;
    stN.inputs[2] <== nullLeaf;
    stNull <== stN.out;

    // =====================================================================================================
    // 4. State machine.
    // =====================================================================================================
    component stIs1 = IsEqual();
    stIs1.in[0] <== st;
    stIs1.in[1] <== 1;
    component stIs2 = IsEqual();
    stIs2.in[0] <== st;
    stIs2.in[1] <== 2;
    component stIs3 = IsEqual();
    stIs3.in[0] <== st;
    stIs3.in[1] <== 3;
    component stIs7 = IsEqual();
    stIs7.in[0] <== st;
    stIs7.in[1] <== 7;
    component stIs8 = IsEqual();
    stIs8.in[0] <== st;
    stIs8.in[1] <== 8;

    (sSETTLE + sCANCEL) * (1 - stIs1.out) === 0;
    (sHB + sTOPUP + sREFI_OPEN) * (1 - stIs2.out) === 0;
    (sREPAY + seizing + sKREAD) * (1 - stIs2.out - stIs8.out) === 0;
    (sREFI_SETTLE + sREFI_CANCEL) * (1 - stIs8.out) === 0;
    sRELEASE * (1 - stIs3.out) === 0;
    sRECLAIM_COLL * (1 - stIs7.out) === 0;

    var stConst = sOPEN + 2 * sSETTLE + 3 * sREPAY + 6 * sRELEASE + 4 * sLIQ + 5 * sDEF + 5 * sFAULT
        + 8 * sREFI_OPEN + 2 * sREFI_SETTLE + 2 * sREFI_CANCEL + 7 * sCANCEL;
    signal stKeep <== (sNOOP + sHB + sTOPUP + sRECLAIM_COLL + sKREAD + sRECLAIM) * st;
    signal stNew <== stConst + stKeep;

    // =====================================================================================================
    // 5. Who acts: knowledge of the key behind borrowerPk, inside the proof. Every action that writes an ACTIVE or
    //    REFI_BIDDING leaf writes the outer layer a fault is judged on (move/v4/loan/sources/action.move `act_by`),
    //    so each is the borrower's alone: a third party can no longer plant that layer (2026-12-06 B1).
    // =====================================================================================================
    component auth = NotePk();
    auth.sk <== authSk;
    component authOk = IsEqual();
    authOk.in[0] <== auth.pk;
    authOk.in[1] <== borrowerPk;
    (sSETTLE + sHB + sTOPUP + sREFI_OPEN + sREFI_SETTLE + sREFI_CANCEL) * (1 - authOk.out) === 0;

    // =====================================================================================================
    // 6. Collateral opening and stored terms opening.
    // =====================================================================================================
    component coll = CollLockNote();
    coll.collAmt <== collAmt;
    coll.loanKey <== loanKey;
    coll.borrowerPk <== borrowerPk;
    coll.collBlind <== collBlind;
    useColl * (coll.note - collNote) === 0;
    useColl * (1 - locked) === 0;

    component termsOld = TermsOuter();
    termsOld.owed <== owed;
    termsOld.maturity_s <== maturity_s;
    termsOld.borrowerPk <== borrowerPk;
    termsOld.lenderPk <== lenderPk;
    termsOld.hRest <== hRest;
    useOldTerms * (termsOld.out - termsCommit) === 0;
    component restOld = TermsRest();
    restOld.principal <== principalOld;
    restOld.rate_bps <== rateOld;
    restOld.encX <== encXOld;
    restOld.encY <== encYOld;
    restOld.salt_t <== saltOld;
    toStored * (hRest - restOld.out) === 0;

    // =====================================================================================================
    // 7. Request, interest and new terms.
    // =====================================================================================================
    // The round a request is for: 0 at OPEN, the stored round at a settle, round + 1 for the commitment a
    // REFI_OPEN stores.
    signal roundKeep <== (1 - sOPEN) * round;
    signal roundNew <== roundKeep + sREFI_OPEN;
    component req = Poseidon(8);
    req.inputs[0] <== DOM_V4REQ();
    req.inputs[1] <== roundNew;
    req.inputs[2] <== principal;
    req.inputs[3] <== max_rate_bps;
    req.inputs[4] <== term_ms;
    req.inputs[5] <== borrowerPk;
    req.inputs[6] <== coll.note;
    req.inputs[7] <== salt_req;
    lockLoan * (req.out - reqCommit) === 0;

    component intr = Interest();
    intr.principal <== principal;
    intr.rate_bps <== max_rate_bps;
    intr.term_ms <== term_ms;
    intr.q_term <== q_term;
    intr.r_term <== r_term;
    intr.q_intr <== q_intr;
    intr.r_intr <== r_intr;
    signal maturityNew <== now_s + intr.term_s;
    component matR = Range(64);
    matR.in <== maturityNew;

    component noPrincipal = IsZero();
    noPrincipal.in <== principal;
    sOPEN * noPrincipal.out === 0;

    component lf = Poseidon(3);
    lf.inputs[0] <== DOM_V4ROUND();
    lf.inputs[1] <== sRECLAIM * (reclaimKey - loanKey) + loanKey;
    lf.inputs[2] <== sRECLAIM * (reclaimRound - round) + round;
    component saltT = Poseidon(4);
    saltT.inputs[0] <== DOM_V4TSALT();
    saltT.inputs[1] <== act;
    saltT.inputs[2] <== lf.out;
    saltT.inputs[3] <== ns;
    component restNew = TermsRest();
    restNew.principal <== principal;
    restNew.rate_bps <== max_rate_bps;
    restNew.encX <== encX;
    restNew.encY <== encY;
    restNew.salt_t <== saltT.out;
    component termsNew = TermsOuter();
    termsNew.owed <== intr.owed;
    termsNew.maturity_s <== maturityNew;
    termsNew.borrowerPk <== borrowerPk;
    termsNew.lenderPk <== lenderPkNew;
    termsNew.hRest <== restNew.out;

    // =====================================================================================================
    // 8. The lock leaf in pool L. A loan settle opens the lender's lock for this loan and round; RECLAIM opens
    //    a lock the caller owns. Both open only a LockV4 leaf (DOM_V4LOCK) under a DOM_V4ROUND field.
    // =====================================================================================================
    component lock = LockV4();
    lock.field <== lf.out;
    lock.ownerPk <== lockLoan * (lenderPkNew - auth.pk) + auth.pk;
    lock.ns <== ns;
    lock.amount <== lockAmt;
    lock.b <== lockB;
    lock.unlock_s <== unlock_s;
    lockLoan * (lockAmt - principal) === 0;

    // The lender's enc point is inside the lock leaf's blind. Poseidon2(encX, encY) is the pool-side format of
    // ../../v3/lib/terms2.circom:18-20 and stays untagged with it.
    component encH = Poseidon(2);
    encH.inputs[0] <== encX;
    encH.inputs[1] <== encY;
    component blindH = Poseidon(3);
    blindH.inputs[0] <== DOM_LOCKB();
    blindH.inputs[1] <== ns;
    blindH.inputs[2] <== encH.out;
    lockLoan * (lockB - blindH.out) === 0;

    component lockTree = MerkleProof(levels);
    lockTree.leaf <== lock.lock;
    lockTree.pathIndices <== lockIndex;
    for (var i = 0; i < levels; i++) lockTree.pathElements[i] <== lockPath[i];
    component lockRootOk = ForceEqualIfEnabled();
    lockRootOk.enabled <== lockOn;
    lockRootOk.in[0] <== rootL;
    lockRootOk.in[1] <== lockTree.root;

    // =====================================================================================================
    // 9. Fee lane. Pool L actions pay under the loan's L snapshot, every other action under the C snapshot.
    // =====================================================================================================
    component early = LessThan(64);
    early.in[0] <== now_s;
    early.in[1] <== unlock_s;
    signal reclaimOn <== sRECLAIM * early.out;
    signal baseLock <== lockOn * lockAmt;
    signal baseRepay <== sREPAY * owed;

    component lane = FeeFlat();
    lane.on <== lockLoan + sREPAY + reclaimOn;
    lane.base <== baseLock + baseRepay;
    lane.fee_bps <== fee_bps;
    lane.fee_min <== fee_min;
    lane.fee_max <== fee_max;
    lane.fee_pk <== fee_pk;
    lane.tX <== tX;
    lane.tY <== tY;
    lane.fee_salt <== fee_salt;
    lane.cfg_version <== laneL * (cfgVerL - cfgVerC) + cfgVerC;
    lane.eph <== eph;
    lane.q <== 0;
    lane.r <== 0;
    lane.fee_commit <== laneL * (feeCommitL - feeCommitC) + feeCommitC;

    // =====================================================================================================
    // 10. Deliveries. E1 goes to the new lender, E2 to the lender of the stored terms. An unused slot runs on
    //     Base8 with a prover-drawn scalar and publishes prover-drawn fillers: an identity point or a zero row
    //     would name the action.
    // =====================================================================================================
    component d1 = EcdhBlind();
    d1.e <== e1;
    d1.pubX <== lockLoan * (encX - BASE8_X()) + BASE8_X();
    d1.pubY <== lockLoan * (encY - BASE8_Y()) + BASE8_Y();
    component d2 = EcdhBlind();
    d2.e <== e2;
    d2.pubX <== toStored * (encXOld - BASE8_X()) + BASE8_X();
    d2.pubY <== toStored * (encYOld - BASE8_Y()) + BASE8_Y();

    component m1 = Poseidon(4);
    m1.inputs[0] <== DOM_V4MASK();
    m1.inputs[1] <== act;
    m1.inputs[2] <== d1.Sx;
    m1.inputs[3] <== 1;
    component m2 = Poseidon(4);
    m2.inputs[0] <== DOM_V4MASK();
    m2.inputs[1] <== act;
    m2.inputs[2] <== d1.Sx;
    m2.inputs[3] <== 2;
    component m3 = Poseidon(4);
    m3.inputs[0] <== DOM_V4MASK();
    m3.inputs[1] <== act;
    m3.inputs[2] <== d1.Sx;
    m3.inputs[3] <== 3;
    component mL = Poseidon(4);
    mL.inputs[0] <== DOM_V4MASK();
    mL.inputs[1] <== act;
    mL.inputs[2] <== d2.Sx;
    mL.inputs[3] <== 4;
    component rL = Poseidon(3);
    rL.inputs[0] <== DOM_V4LBLIND();
    rL.inputs[1] <== act;
    rL.inputs[2] <== d2.Sx;

    // =====================================================================================================
    // 11. Health arithmetic.
    // =====================================================================================================
    // The heartbeat step k is private: Move publishes the floor for k = 1, 4 and 8 in every call and the proof
    // picks one, so the step a borrower chose is not readable.
    component hbK1 = IsEqual();
    hbK1.in[0] <== hbK;
    hbK1.in[1] <== 1;
    component hbK4 = IsEqual();
    hbK4.in[0] <== hbK;
    hbK4.in[1] <== 4;
    component hbK8 = IsEqual();
    hbK8.in[0] <== hbK;
    hbK8.in[1] <== 8;
    hbK1.out + hbK4.out + hbK8.out === 1;
    signal floorA <== hbK1.out * floorPub[0];
    signal floorB <== hbK4.out * floorPub[1];
    signal floorC <== hbK8.out * floorPub[2];
    signal floorSel <== floorA + floorB + floorC;

    signal priceDown <== openish * pDown;
    signal priceUp <== priced * pUpSpot;
    signal priceFloor <== sHB * floorSel;
    component spot = ValueAt();
    spot.amount <== collAmt;
    spot.price <== priceDown + priceUp + priceFloor;
    spot.c_dec <== c_dec;
    spot.l_dec <== l_dec;
    spot.expo <== expo;
    spot.q <== q_spot;
    spot.r <== r_spot;
    component ema = ValueAt();
    ema.amount <== collAmt;
    ema.price <== sLIQ * pUpEma;
    ema.c_dec <== c_dec;
    ema.l_dec <== l_dec;
    ema.expo <== expo;
    ema.q <== q_ema;
    ema.r <== r_ema;

    // OPEN: principal against the LTV line. SETTLE, REFI_SETTLE: the new owed against it. Every other action: the
    // stored owed against the liquidation line.
    signal debtOpen <== sOPEN * principal;
    signal debtNew <== lockLoan * intr.owed;
    signal debtOld <== (1 - openish) * owed;
    component overS = OverLine();
    overS.v <== spot.v;
    overS.owed <== debtOpen + debtNew + debtOld;
    overS.liq_bps <== openish * (ltvNow - liq_bps) + liq_bps;
    component overE = OverLine();
    overE.v <== ema.v;
    overE.owed <== owed;
    overE.liq_bps <== liq_bps;
    (openish + sHB) * overS.over === 0;
    sLIQ * (1 - overS.over) === 0;
    sLIQ * (1 - overE.over) === 0;

    component noLtv = IsZero();
    noLtv.in <== ltvNow;
    lockLoan * noLtv.out === 0;

    // HEARTBEAT binds the new expiry, DEFAULT binds now_s. DEFAULT owns the second maturity_s + 300 (D-M12).
    signal expiryNew <== 300 * expQ;
    component expQR = Num2Bits(55);
    expQR.in <== expQ;
    component due = DeadlineEarly();
    due.time_s <== sHB * (expiryNew - now_s) + now_s;
    due.maturity_s <== maturity_s;
    sHB * (1 - due.early) === 0;
    sDEF * due.early === 0;

    signal keeperA <== (sLIQ + sFAULT) * keeper_liq_bps;
    signal keeperB <== sDEF * keeper_default_bps;
    signal keeper_bps <== keeperA + keeperB;
    component rates = RateSumLe();
    rates.a <== fee_bps;
    rates.b <== keeper_bps;
    rates.cap <== bonus_bps;
    seizing * (1 - rates.ok) === 0;

    signal debt <== priced * owed;
    signal prodT <== debt * (10000 + bonus_bps);
    component divT = DivRem(80);
    divT.num <== prodT;
    divT.den <== 10000;
    divT.q <== q_target;
    divT.r <== r_target;
    signal seizePrice <== priced * (pUpSpot - 1) + 1;
    component collFor = CollFor();
    collFor.value <== q_target;
    collFor.price <== seizePrice;
    collFor.c_dec <== c_dec;
    collFor.l_dec <== l_dec;
    collFor.expo <== expo;
    collFor.q <== q_seize;
    collFor.r <== r_seize;
    component capped = Min184();
    capped.a <== collFor.out;
    capped.b <== collAmt;
    // FAULT seizes the whole lock at no price, as V3's MODE_FAULT (move/v3/loan/sources/liquidation.move:520-523).
    signal seizePriced <== priced * capped.out;
    signal seize <== seizePriced + sFAULT * collAmt;

    signal prodK <== seize * keeper_bps;
    component divK = DivRem(64);
    divK.num <== prodK;
    divK.den <== 10000;
    divK.q <== q_kf;
    divK.r <== r_kf;

    signal added <== sTOPUP * addAmt;
    signal avail <== collAmt + added;
    signal kept <== keeping * avail;
    signal seizable <== seizing * avail;

    component blind0 = OutBlind(0);
    blind0.collBlind <== collBlind;
    blind0.nonce <== nonce;
    component blind1 = OutBlind(1);
    blind1.collBlind <== collBlind;
    blind1.nonce <== nonce;

    // out0 + out1 + out2 = avail on every collateral action: (kept + seize - q_kf) + (seizable - seize) + q_kf.
    signal relockPk <== (sHB + sTOPUP) * coll.lockPk;
    signal releasePk <== sREL * borrowerPk;
    signal seizePk <== seizing * lenderPk;
    signal out0Amt <== kept + seize - q_kf;
    component out0 = Note();
    out0.amount <== out0Amt;
    out0.pk <== relockPk + releasePk + seizePk;
    out0.blinding <== blind0.out;
    component out1 = Note();
    out1.amount <== seizable - seize;
    out1.pk <== seizing * (borrowerPk - outPk[6]) + outPk[6];
    out1.blinding <== seizing * (blind1.out - outBlind[6]) + outBlind[6];
    component out2 = Note();
    out2.amount <== q_kf;
    out2.pk <== outPk[7];
    out2.blinding <== outBlind[7];

    // =====================================================================================================
    // 12. The 2-input spend and its conservation. Outside OPEN, TOPUP and REPAY the right side is 0 and both
    //     inputs are u64, so both are zero notes and JoinSplit2 skips their root check.
    // =====================================================================================================
    component js = JoinSplit2(levels);
    js.root <== sREPAY * (rootL - rootC) + rootC;
    js.nullifier[0] <== jsNull[0];
    js.nullifier[1] <== jsNull[1];
    for (var i = 0; i < 2; i++) {
        js.inAmount[i] <== inAmount[i];
        js.inPrivateKey[i] <== inPrivateKey[i];
        js.inBlinding[i] <== inBlinding[i];
        js.inPathIndices[i] <== inPathIndices[i];
        for (var j = 0; j < levels; j++) js.inPathElements[i][j] <== inPathElements[i][j];
    }
    signal changeC <== jsC * cAmt;
    signal changeL <== sREPAY * cAmt;
    signal spendOpen <== sOPEN * collAmt;
    signal spendRepay <== sREPAY * (owed + lane.fee);
    js.sumIns === spendOpen + added + spendRepay + changeC + changeL;

    // =====================================================================================================
    // 13. Pool L: 2 nullifiers, 4 leaves. Pool C: the same.
    // =====================================================================================================
    component dummy[4];
    for (var i = 0; i < 4; i++) {
        dummy[i] = DummyNull();
        dummy[i].seed <== dummySeed[i];
    }
    signal nL0Js <== sREPAY * (jsNull[0] - dummy[0].out);
    signal nL0Lock <== lockOn * (lock.N - dummy[0].out);
    signal nL0 <== dummy[0].out + nL0Js + nL0Lock;
    signal nL1 <== sREPAY * (jsNull[1] - dummy[1].out) + dummy[1].out;
    signal nC0 <== jsC * (jsNull[0] - dummy[2].out) + dummy[2].out;
    signal nC1 <== jsC * (jsNull[1] - dummy[3].out) + dummy[3].out;

    // L0: SETTLE principal - fee; REFI_SETTLE principal - fee - owed; RECLAIM lockAmt - fee; REPAY owed to the
    // lender under the ECDH blind. Note's u64 range is the check that the fee and the payoff fit the lock.
    signal l0Lock <== lockOn * (lockAmt - lane.fee);
    signal l0Owed <== (sREPAY - sREFI_SETTLE) * owed;
    component l0 = Note();
    l0.amount <== l0Lock + l0Owed;
    l0.pk <== sREPAY * (lenderPk - outPk[0]) + outPk[0];
    l0.blinding <== sREPAY * (rL.out - outBlind[0]) + outBlind[0];

    component l1Pad = PadLeaf();
    l1Pad.pk <== outPk[1];
    l1Pad.blinding <== outBlind[1];
    signal l1 <== laneL * (lane.fee_note - l1Pad.out) + l1Pad.out;

    // L2: REFI_SETTLE payoff to the stored lender, REPAY change, a zero note otherwise.
    signal l2Payoff <== sREFI_SETTLE * owed;
    component l2 = Note();
    l2.amount <== l2Payoff + changeL;
    l2.pk <== sREFI_SETTLE * (lenderPk - outPk[2]) + outPk[2];
    l2.blinding <== sREFI_SETTLE * (rL.out - outBlind[2]) + outBlind[2];

    component l3 = PadLeaf();
    l3.pk <== outPk[3];
    l3.blinding <== outBlind[3];

    // C0: out0 when the collateral leaves the loan; the spend's change on OPEN and TOPUP; a zero note otherwise.
    // On HEARTBEAT and TOPUP out0 is the re-locked note and stays in the state leaf.
    component c0Alt = Note();
    c0Alt.amount <== changeC;
    c0Alt.pk <== outPk[4];
    c0Alt.blinding <== outBlind[4];
    signal c0 <== unlockers * (out0.out - c0Alt.out) + c0Alt.out;

    component c1Pad = PadLeaf();
    c1Pad.pk <== outPk[5];
    c1Pad.blinding <== outBlind[5];
    signal c1 <== laneL * (c1Pad.out - lane.fee_note) + lane.fee_note;

    // dir = 1: pool A is pool L. dir = 0: pool A is pool C. A wrong dir puts each pool's rows under the other's.
    dir * (1 - dir) === 0;
    signal rowsL[7] <== [rootL, nL0, nL1, l0.out, l1, l2.out, l3.out];
    signal rowsC[7] <== [rootC, nC0, nC1, c0, c1, out1.out, out2.out];
    signal rowsA[7];
    signal rowsB[7];
    for (var i = 0; i < 7; i++) {
        rowsA[i] <== rowsC[i] + dir * (rowsL[i] - rowsC[i]);
        rowsB[i] <== rowsL[i] + rowsC[i] - rowsA[i];
    }
    component ha = Poseidon(8);
    ha.inputs[0] <== DOM_V4L();
    component hb = Poseidon(8);
    hb.inputs[0] <== DOM_V4C();
    for (var i = 0; i < 7; i++) {
        ha.inputs[1 + i] <== rowsA[i];
        hb.inputs[1 + i] <== rowsB[i];
    }
    hA <== ha.out;
    hB <== hb.out;

    // =====================================================================================================
    // 14. Delivery rows. ct1, ct2: the collateral opening to the new lender. ct3: the new state key to the new
    //     lender. ct4..ct8 (section 17): the rest of the new leaf the new lender cannot know. TOPUP: the re-locked
    //     amount to the stored lender in ct1; REFI_OPEN: the new request commitment. With these the current lender
    //     rebuilds every ACTIVE and REFI_BIDDING leaf (HEARTBEAT by search over the public floors and the 300 s
    //     expiry grid, REFI_CANCEL by rule), which FAULT needs.
    // =====================================================================================================
    // A settle rotates the state key, so the lender that was paid off can no longer follow the loan's leaves.
    signal stKeyOut <== lockLoan * (stKeyNew - stKey) + stKey;

    signal ct1Lock <== lockLoan * (collAmt + m1.out - fill[0]);
    signal ct1Top <== sTOPUP * (out0Amt + mL.out - fill[0]);
    signal ct1Refi <== sREFI_OPEN * (reqNew + mL.out - fill[0]);
    signal ct1 <== fill[0] + ct1Lock + ct1Top + ct1Refi;
    signal ct2 <== lockLoan * (collBlind + m2.out - fill[1]) + fill[1];
    signal ct3 <== lockLoan * (stKeyOut + m3.out - fill[2]) + fill[2];

    // =====================================================================================================
    // 15. Timing rules, all against the public now_s and the public close grid start.
    // =====================================================================================================
    // OPEN, REFI_OPEN: the close is 1, 6, 24 or 72 steps of 300 s after gridStart_s.
    signal winA <== (kWin - 1) * (kWin - 6);
    signal winB <== (kWin - 24) * (kWin - 72);
    signal winAB <== winA * winB;
    newRound * winAB === 0;
    signal closeNew <== gridStart_s + 300 * kWin;

    component afterClose = LessEqThan(64);
    afterClose.in[0] <== close_s;
    afterClose.in[1] <== now_s;
    component beforeBy = LessEqThan(64);
    beforeBy.in[0] <== now_s;
    beforeBy.in[1] <== settle_by_s;
    lockLoan * (2 - afterClose.out - beforeBy.out) === 0;

    // CANCEL: the borrower at any time, anyone once the settle window has passed. REFI_CANCEL is section 5's.
    component late = LessThan(64);
    late.in[0] <== settle_by_s;
    late.in[1] <== now_s;
    signal cancelBlocked <== (1 - authOk.out) * (1 - late.out);
    sCANCEL * cancelBlocked === 0;

    // HEARTBEAT: now + gap <= expiry <= now + 86400, expiry >= the stored one, now >= hb_at + gap. Every operand
    // is a u64 plus at most a 32-bit gap, so under 2^65.
    component hbLo = LessEqThan(65);
    hbLo.in[0] <== now_s + hb_gap_s;
    hbLo.in[1] <== expiryNew;
    component hbHi = LessEqThan(65);
    hbHi.in[0] <== expiryNew;
    hbHi.in[1] <== now_s + 86400;
    component hbLater = LessEqThan(65);
    hbLater.in[0] <== hb_expiry_s;
    hbLater.in[1] <== expiryNew;
    component hbGap = LessEqThan(65);
    hbGap.in[0] <== hb_at_s + hb_gap_s;
    hbGap.in[1] <== now_s;
    sHB * (4 - hbLo.out - hbHi.out - hbLater.out - hbGap.out) === 0;

    // KEEPER_READ: the cover has lapsed, or the floor is set and the lower live price is under it at the floor's
    // exponent (D-M7).
    component expired = LessEqThan(64);
    expired.in[0] <== hb_expiry_s;
    expired.in[1] <== now_s;
    component spotLower = LessThan(64);
    spotLower.in[0] <== pUpSpot;
    spotLower.in[1] <== pUpEma;
    signal low <== spotLower.out * (pUpSpot - pUpEma) + pUpEma;
    component below = LessThan(64);
    below.in[0] <== low;
    below.in[1] <== floor_price;
    component floorZero = IsZero();
    floorZero.in <== floor_price;
    component sameExpo = IsEqual();
    sameExpo.in[0] <== expo;
    sameExpo.in[1] <== floor_expo;
    signal underA <== (1 - floorZero.out) * below.out;
    signal underB <== underA * sameExpo.out;
    signal underC <== (1 - expired.out) * underB;
    sKREAD * (1 - expired.out - underC) === 0;

    // A KEEPER_READ proof verifies only where Move puts DOM_V4KREAD in the relayer slot, which is the Seal policy
    // and never the entry point; every other action is refused there. So a read is never applied as a transition.
    component kreadSlot = IsEqual();
    kreadSlot.in[0] <== relayerField;
    kreadSlot.in[1] <== DOM_V4KREAD();
    sKREAD === kreadSlot.out;

    // =====================================================================================================
    // 16. New state.
    // =====================================================================================================
    signal nonceNew <== (1 - sOPEN) * (nonce + 1);
    component nonceR = Range(64);
    nonceR.in <== nonceNew;

    // A settle lowers the stored LTV limit to the market's, never raises it.
    component ltvLt = LessThan(14);
    ltvLt.in[0] <== ltvNow;
    ltvLt.in[1] <== ltv_bps;
    signal ltvMin <== ltvLt.out * (ltvNow - ltv_bps) + ltv_bps;
    signal ltvOpen <== sOPEN * ltvNow;
    signal ltvSettle <== lockLoan * ltvMin;
    signal ltvKeep <== (1 - openish) * ltv_bps;
    signal ltvNew <== ltvOpen + ltvSettle + ltvKeep;

    signal termsSet <== lockLoan * termsNew.out;
    signal termsKeep <== (1 - openish) * termsCommit;
    signal termsCommitNew <== termsSet + termsKeep;

    signal collOpen <== sOPEN * coll.note;
    signal collRelock <== (sHB + sTOPUP) * out0.out;
    signal collKeep <== (1 - sOPEN - sHB - sTOPUP - unlockers) * collNote;
    signal collNoteNew <== collOpen + collRelock + collKeep;
    signal lockedNew <== sOPEN + (1 - sOPEN - unlockers) * locked;

    // A round that leaves OPEN keeps no times.
    signal reqOpen <== sOPEN * req.out;
    signal reqRefi <== sREFI_OPEN * reqNew;
    signal reqKeep <== (1 - newRound) * reqCommit;
    signal closeSet <== newRound * closeNew;
    signal closeKeep <== keepRound * close_s;
    signal settleBySet <== newRound * (closeNew + 86400);
    signal settleByKeep <== keepRound * settle_by_s;
    component newRoundH = StateRound();
    newRoundH.reqCommit <== reqOpen + reqRefi + reqKeep;
    newRoundH.close_s <== closeSet + closeKeep;
    newRoundH.settle_by_s <== settleBySet + settleByKeep;

    // A heartbeat sets the cover, a settle starts the 600 s grace, a repay and every unlock clear it.
    var coverKeep = 1 - sHB - lockLoan - sOPEN - sREPAY - unlockers;
    signal floorSet <== sHB * floorSel;
    signal floorKeep <== coverKeep * floor_price;
    signal floorExpoSet <== sHB * expo;
    signal floorExpoKeep <== coverKeep * floor_expo;
    signal hbExpSet <== sHB * expiryNew;
    signal hbExpGrace <== lockLoan * (now_s + 600);
    signal hbExpKeep <== coverKeep * hb_expiry_s;
    signal hbAtSet <== sHB * now_s;
    signal hbAtKeep <== coverKeep * hb_at_s;
    component newCover = StateCover();
    newCover.floor_price <== floorSet + floorKeep;
    newCover.floor_expo <== floorExpoSet + floorExpoKeep;
    newCover.hb_expiry_s <== hbExpSet + hbExpGrace + hbExpKeep;
    newCover.hb_at_s <== hbAtSet + hbAtKeep;
    newCover.locked <== lockedNew;

    component newLeaf = StateLeaf();
    newLeaf.tag <== (noLoan + sFAULT) * (DOM_STPAD() - DOM_ST()) + DOM_ST();
    newLeaf.venue <== venue;
    newLeaf.loanKey <== loanKey;
    newLeaf.borrowerPk <== borrowerPk;
    newLeaf.stKey <== stKeyOut;
    newLeaf.state <== stNew;
    newLeaf.round <== roundNew;
    newLeaf.nonce <== nonceNew;
    newLeaf.ltv_bps <== ltvNew;
    newLeaf.termsCommit <== termsCommitNew;
    newLeaf.collNote <== collNoteNew;
    newLeaf.hRound <== newRoundH.out;
    newLeaf.hCover <== newCover.out;
    newLeaf.hCfg <== cfg.out;
    signal shownOld <== showOld * (oldLeaf.out - newLeaf.out);
    stLeaf <== newLeaf.out + shownOld;

    // =====================================================================================================
    // 17. Keeper delivery: the new leaf's opening under e3·(kX, kY), in every action. On a new ACTIVE or
    //     REFI_BIDDING leaf each opening below is one the proof checked (useOldTerms, useColl), so the keeper can
    //     always rebuild stLeaf and prove LIQUIDATE or DEFAULT. The only fault left is a Seal outer layer that does
    //     not decrypt to a c1 matching h1 (move/v4/loan/sources/outer.move).
    // =====================================================================================================
    component d3 = EcdhBlind();
    d3.e <== e3;
    d3.pubX <== kX;
    d3.pubY <== kY;

    signal kOpen[32];
    kOpen[0] <== loanKey;
    kOpen[1] <== borrowerPk;
    kOpen[2] <== stKeyOut;
    kOpen[3] <== stNew;
    kOpen[4] <== roundNew;
    kOpen[5] <== nonceNew;
    kOpen[6] <== ltvNew;
    kOpen[7] <== reqOpen + reqRefi + reqKeep;
    kOpen[8] <== closeSet + closeKeep;
    kOpen[9] <== settleBySet + settleByKeep;
    kOpen[10] <== floorSet + floorKeep;
    kOpen[11] <== floorExpoSet + floorExpoKeep;
    kOpen[12] <== hbExpSet + hbExpGrace + hbExpKeep;
    kOpen[13] <== hbAtSet + hbAtKeep;
    kOpen[14] <== lockedNew;
    kOpen[15] <== feeCommitL;
    kOpen[16] <== cfgVerL;
    kOpen[17] <== feeCommitC;
    kOpen[18] <== cfgVerC;
    kOpen[19] <== liq_bps;
    kOpen[20] <== bonus_bps;
    kOpen[21] <== keeper_liq_bps;
    kOpen[22] <== keeper_default_bps;
    kOpen[23] <== c_dec;
    kOpen[24] <== l_dec;
    kOpen[25] <== hb_gap_s;
    kOpen[26] <== (sHB + sTOPUP) * (out0Amt - collAmt) + collAmt;
    kOpen[27] <== (sHB + sTOPUP) * (blind0.out - collBlind) + collBlind;
    kOpen[28] <== lockLoan * (intr.owed - owed) + owed;
    kOpen[29] <== lockLoan * (maturityNew - maturity_s) + maturity_s;
    kOpen[30] <== lockLoan * (lenderPkNew - lenderPk) + lenderPk;
    kOpen[31] <== lockLoan * (restNew.out - hRest) + hRest;

    // Sixteen masks per permutation of width 17: one state element stays unpublished, so a reader who knows every
    // plaintext of a delivery cannot run the permutation back to e3·(kX, kY).
    component km[2];
    for (var b = 0; b < 2; b++) {
        km[b] = PoseidonEx(16, 16);
        km[b].initialState <== 0;
        km[b].inputs[0] <== DOM_V4KMASK();
        km[b].inputs[1] <== d3.Sx;
        km[b].inputs[2] <== b;
        for (var j = 3; j < 16; j++) km[b].inputs[j] <== 0;
    }
    signal kct[32];
    for (var i = 0; i < 32; i++) kct[i] <== kOpen[i] + km[i \ 16].out[i % 16];

    // h1 is c1's only public trace. The key point is not in it: Move folds its pinned (kX, kY) into hCtx, so a proof
    // to any other key fails at the action, not later at a fault.
    component hk1 = Poseidon(16);
    hk1.inputs[0] <== DOM_V4K();
    hk1.inputs[1] <== d3.Ex;
    hk1.inputs[2] <== d3.Ey;
    for (var i = 0; i < 13; i++) hk1.inputs[3 + i] <== kct[i];
    component hk2 = Poseidon(16);
    hk2.inputs[0] <== hk1.out;
    for (var i = 0; i < 15; i++) hk2.inputs[1 + i] <== kct[13 + i];
    component hk3 = Poseidon(5);
    hk3.inputs[0] <== hk2.out;
    for (var i = 0; i < 4; i++) hk3.inputs[1 + i] <== kct[28 + i];

    // ct4..ct8 to the new lender on a settle: five masks of one width-6 permutation, one state element unpublished.
    component lm = PoseidonEx(5, 5);
    lm.initialState <== 0;
    lm.inputs[0] <== DOM_V4LMASK();
    lm.inputs[1] <== act;
    lm.inputs[2] <== d1.Sx;
    lm.inputs[3] <== 0;
    lm.inputs[4] <== 0;
    signal lView[5];
    lView[0] <== loanKey;
    lView[1] <== borrowerPk;
    lView[2] <== nonceNew;
    lView[3] <== ltvNew;
    lView[4] <== reqCommit;
    signal ctView[5];
    for (var i = 0; i < 5; i++) ctView[i] <== lockLoan * (lView[i] + lm.out[i] - fill[3 + i]) + fill[3 + i];

    component hd = Poseidon(16);
    hd.inputs[0] <== DOM_V4D();
    hd.inputs[1] <== lane.ephX;
    hd.inputs[2] <== lane.ephY;
    hd.inputs[3] <== lane.fee_ct;
    hd.inputs[4] <== d1.Ex;
    hd.inputs[5] <== d1.Ey;
    hd.inputs[6] <== d2.Ex;
    hd.inputs[7] <== d2.Ey;
    hd.inputs[8] <== ct1;
    hd.inputs[9] <== ct2;
    hd.inputs[10] <== ct3;
    for (var i = 0; i < 5; i++) hd.inputs[11 + i] <== ctView[i];
    hDel <== hd.out;

    // =====================================================================================================
    // 18. Context digest. extHash is Move's keccak over every output note ciphertext and blob it stores
    //     (move/v4/loan/sources/digests.move `ext`), so no relayer can swap a ciphertext under a valid proof.
    // =====================================================================================================
    component hpx = Poseidon(8);
    hpx.inputs[0] <== DOM_V4PX();
    hpx.inputs[1] <== pDown;
    hpx.inputs[2] <== pUpSpot;
    hpx.inputs[3] <== pUpEma;
    hpx.inputs[4] <== floorPub[0];
    hpx.inputs[5] <== floorPub[1];
    hpx.inputs[6] <== floorPub[2];
    hpx.inputs[7] <== expo;

    // ---------------------------------------------------------------------------------------------------
    // AGENT-LIMITS SEAM (V4-6, ON HOLD). Nothing of the cap sub-circuit is built or counted. It joins here and
    // nowhere else: it reads `principal`, `lockAmt`, `collAmt + added` and the one-hot `s[]`, opens the limit
    // commitment and its running total, and its one digest replaces AGENT_LIMITS_DIGEST_ON_HOLD() below, which
    // move/v4/loan/sources/digests.move folds as the same constant.
    // ---------------------------------------------------------------------------------------------------
    // The leaf's venue picks the market, so a loan never changes direction and old leaves stay valid.
    component hDir = Poseidon(5);
    hDir.inputs[0] <== DOM_V4DIR();
    hDir.inputs[1] <== venue;
    hDir.inputs[2] <== hpx.out;
    hDir.inputs[3] <== hMarket;
    hDir.inputs[4] <== ltvNow;
    signal hDirAB <== hDir.out + dir * (hDirOther - hDir.out);
    signal hDirBA <== hDir.out + hDirOther - hDirAB;

    component hc2 = Poseidon(12);
    hc2.inputs[0] <== DOM_V4CTX2();
    hc2.inputs[1] <== hDirAB;
    hc2.inputs[2] <== hDirBA;
    hc2.inputs[3] <== now_s;
    hc2.inputs[4] <== gridStart_s;
    hc2.inputs[5] <== extHash;
    hc2.inputs[6] <== relayerField;
    hc2.inputs[7] <== kX;
    hc2.inputs[8] <== kY;
    hc2.inputs[9] <== hk3.out;
    hc2.inputs[10] <== faultRoot;
    hc2.inputs[11] <== AGENT_LIMITS_DIGEST_ON_HOLD();
    hCtx <== hc2.out;

    // =====================================================================================================
    // 19. KEEPER_READ opens the current leaf only: its spend nullifier, kept private, lies in a gap of the book's
    //     spent IMT under imtRoot, a root of the book's ring (move/v4/loan/sources/spent_imt.move). A superseded
    //     leaf's spend nullifier is in the set, so it has no gap. imtRoot is 0 for every other action.
    // =====================================================================================================
    signal input imtRoot;
    signal input imtLowValue;
    signal input imtLowNextIndex;
    signal input imtLowNextValue;
    signal input imtLowIndex;
    signal input imtPath[IMT_LEVELS()];
    (1 - sKREAD) * imtRoot === 0;
    component spendN = Poseidon(3);
    spendN.inputs[0] <== DOM_STNULL();
    spendN.inputs[1] <== stKey;
    spendN.inputs[2] <== oldLeaf.out;
    component gap = SpentGap(IMT_LEVELS());
    gap.enabled <== sKREAD;
    gap.x <== spendN.out;
    gap.root <== imtRoot;
    gap.lowValue <== imtLowValue;
    gap.lowNextIndex <== imtLowNextIndex;
    gap.lowNextValue <== imtLowNextValue;
    gap.lowIndex <== imtLowIndex;
    for (var i = 0; i < IMT_LEVELS(); i++) gap.path[i] <== imtPath[i];
}

component main {public [stRoot, imtRoot]} = LoanAction(20);
