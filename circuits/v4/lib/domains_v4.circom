pragma circom 2.1.6;

// V4 tags: the ASCII text as a big-endian integer, the rule of ../../v3/lib/domains.circom:3.
// move/v4/loan/sources/domains.move holds the same values; circuits/v4/test/loan-action-ref.test.mjs pins each against
// its text.

// ess4/st
function DOM_ST() {
    return 28555911281734516;
}

// ess4/stpad
function DOM_STPAD() {
    return 479088691650496836952420;
}

// ess4/stnull
function DOM_STNULL() {
    return 122646705062527190227577964;
}

// ess4/stopen
function DOM_STOPEN() {
    return 122646705062527190244025710;
}

// ess4/stdummy
function DOM_STDUMMY() {
    return 31397556496006960655310351737;
}

// ess4/stcfg
function DOM_STCFG() {
    return 479088691650496836101735;
}

// ess4/stround
function DOM_STROUND() {
    return 31397556496006960715339755108;
}

// ess4/stcover
function DOM_STCOVER() {
    return 31397556496006960650915308914;
}

// ess4/v4l
function DOM_V4L() {
    return 7310313288124216428;
}

// ess4/v4c
function DOM_V4C() {
    return 7310313288124216419;
}

// ess4/v4d
function DOM_V4D() {
    return 7310313288124216420;
}

// ess4/v4ctx2. hCtx's tag since P2: both direction digests and the fault root.
function DOM_V4CTX2() {
    return 122646705062530213699942450;
}

// ess4/v4dir. One market direction's digest inside hCtx.
function DOM_V4DIR() {
    return 479088691650508647328114;
}

// ess4/mask
function DOM_V4MASK() {
    return 1871440201759651361643;
}

// ess4/v4k
function DOM_V4K() {
    return 7310313288124216427;
}

// ess4/kmask
function DOM_V4KMASK() {
    return 479088691650462358795115;
}

// ess4/v4px
function DOM_V4PX() {
    return 1871440201759799406712;
}

// ess4/req
function DOM_V4REQ() {
    return 7310313288123966833;
}

// ess4/tsalt
function DOM_V4TSALT() {
    return 479088691650501114162292;
}

// ess4/lblind
function DOM_V4LBLIND() {
    return 122646705062519416302431844;
}

// ess4/kread. The value Move's Seal policy puts in hCtx's relayer slot; the entry point never does.
function DOM_V4KREAD() {
    return 479088691650462442938724;
}

// ess4/krnull. KEEPER_READ's nullifier tag: never the tag of the nullifier that spends the leaf.
function DOM_V4KRNULL() {
    return 122646705062518385544621164;
}

// ess4/lmask
function DOM_V4LMASK() {
    return 479088691650466653762411;
}

// ess4/round. A V4 lock's field, so a V4 proof never opens a V3 lock (`lock_field`, move/v3/loan/sources/loan.move:345).
function DOM_V4ROUND() {
    return 479088691650492458430052;
}

// ess4/lock. LockV4's key tag (lock_v4.circom): V3's Lock5 hashes DOM_LOCK there.
function DOM_V4LOCK() {
    return 1871440201759635497835;
}

// ess4/lnull. LockV4's nullifier tag: V3's Lock5 uses DOM_LNULL.
function DOM_V4LNULL() {
    return 479088691650466671848556;
}

// V4-6 agent limits are ON HOLD. The cap sub-circuit's digest takes this slot of hCtx when it is built.
function AGENT_LIMITS_DIGEST_ON_HOLD() {
    return 0;
}

// ess4/js2. JS4C's hCtx tag (joinsplit/js4c.circom): pool.move h_ctx_js2 folds the same twelve rows; JS4 keeps DOM_JS.
function DOM_JS2() {
    return 7310313288123446066;
}

// ess4/capid. A cap's id: Poseidon4 over the owner key, the agent key and capKey (cap.circom CapId).
function DOM_CAPID() {
    return 479088691650427798710628;
}

// ess4/cappk. A capped note's key. No Poseidon1(sk) opener reaches a Poseidon2 under this tag.
function DOM_CAPPK() {
    return 479088691650427798712427;
}

// ess4/capnk. A capped note's nullifier key, in sk's place in JoinSplit2's nullifier.
function DOM_CAPNK() {
    return 479088691650427798711915;
}

// ess4/capst. The cap state leaf, a Poseidon7: every other pool leaf is a Poseidon3.
function DOM_CAPST() {
    return 479088691650427798713204;
}

// ess4/capnul. The cap state's nullifier, one per sequence number.
function DOM_CAPNUL() {
    return 122646705062509516470252908;
}

// ess4/capbl. The cap state leaf's blind, per writing proof (cap.circom CapState).
function DOM_CAPBL() {
    return 479088691650427798708844;
}

// ess4/capcb. The agent-mode change note's blinding, so the owner rebuilds the note from capKey and the call's ephX.
function DOM_CAPCB() {
    return 479088691650427798709090;
}

// ess4/capct. The additive pad of cap_ct0 and cap_ct1 (fee_ct's construction, ../../v3/lib/fee_lane.circom:19).
function DOM_CAPCT() {
    return 479088691650427798709108;
}

// ess4/imt. The leaf of the book's spent IMT (move/v4/loan/sources/spent_imt.move).
function DOM_V4IMT() {
    return 7310313288123379060;
}
