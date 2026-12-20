#!/usr/bin/env python3
"""Each deleted R3 check on a PROVED line is already forced by constraints that stay.

A DETECTED line is a deletion that is NOT implied: it widens what the circuit accepts,
and only the determinism check that line cites catches it. The written argument is the
prose on the line. The checks under it are what fails when a cited line moves or a
bound no longer holds. Run from the repo root:

    python3 formal/circuits/r3-implied.py
"""

from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
P = 21888242871839275222246405745257275088548364400416034343698204186575808495617
L = 2736030358979909402780800718157159386076813972158567259200215660948447373041
A_ED = 168700
D_ED = 168696
U = lambda n: 1 << n


def text(rel):
    return (ROOT / rel).read_text()


def line(rel, n):
    return text(rel).splitlines()[n - 1]


def pin(rel, n, snippet):
    got = line(rel, n)
    if snippet not in got:
        raise SystemExit(f"{rel}:{n} no longer contains {snippet!r}\n  got: {got.strip()}")


def less_eq_out_is_one(n, a, b):
    """LessEqThan(n)(a, b) has a witness with out = 1."""
    return ((a - b - 1 + U(n)) % P) < U(n)


def on_curve(x, y):
    return (A_ED * x * x + y * y - (1 + D_ED * x * x * y * y)) % P == 0


def ed_add(p1, p2):
    x1, y1 = p1
    x2, y2 = p2
    den_x = (1 + D_ED * x1 * x2 * y1 * y2) % P
    den_y = (1 - D_ED * x1 * x2 * y1 * y2) % P
    x3 = (x1 * y2 + y1 * x2) * pow(den_x, -1, P) % P
    y3 = (y1 * y2 - A_ED * x1 * x2) * pow(den_y, -1, P) % P
    return x3, y3


PROVED = []
DETECTED = []


def prove(mid, reason):
    if "not implied" in reason:
        raise SystemExit(f"{mid}: a not-implied deletion goes through detect(), not prove()")
    PROVED.append((mid, reason))


def detect(mid, reason):
    DETECTED.append((mid, reason))


def constants_and_widths():
    pin("circuits/v3/lib/domains.circom", 212, "return 1000;")
    pin("circuits/v3/lib/fee_lane.circom", 55, "signal bpsMax <== MAX_FEE_BPS();")
    pin("circuits/v3/lib/fee_lane.circom", 56, "component bpsMaxB = Num2Bits(14);")
    assert 1000 < U(14)
    prove(
        "v3-lib-fee_lane-FeeLane-L56",
        "MAX_FEE_BPS() is 1000, and 1000 < 2^14, so Num2Bits(14) of that constant accepts every witness",
    )

    pin("circuits/v3/lib/divrem.circom", 22, "nz.out === 0;")
    pin("circuits/v3/lib/divrem.circom", 26, "component q64 = Num2Bits(64);")
    pin("circuits/v3/lib/divrem.circom", 32, "component lt64 = LessThan(64);")
    pin("circuits/v3/lib/divrem.circom", 35, "lt64.out === 1;")
    for nb in (64, 80, 96):
        # Both inputs of LessThan(nb) are Num2Bits(nb) in the same branch, so they lie in [0, 2^nb).
        # Then r + 2^nb - den is in (0, 2^(nb+1)) and its high bit is 0 exactly when r < den.
        # r < den with r >= 0 forces den >= 1, which is nz.out === 0.
        assert 0 + U(nb) - 0 >= U(nb)
        assert 0 + U(nb) - 1 < U(nb)
        assert U(nb) - 1 + U(nb) - (U(nb) - 1) == U(nb)
    prove(
        "v3-lib-divrem-DivRem-L22",
        "each width ranges r and den and forces r < den, and r < den with r >= 0 forces den >= 1",
    )


def fee_lane_clamps():
    pin("circuits/v3/lib/fee_lane.circom", 47, "component baseR = Num2Bits(64);")
    pin("circuits/v3/lib/fee_lane.circom", 51, "component maxR = Num2Bits(64);")
    pin("circuits/v3/lib/fee_lane.circom", 49, "component minR = Num2Bits(64);")
    pin("circuits/v3/lib/fee_lane.circom", 70, "component qR = Num2Bits(64);")
    pin("circuits/v3/lib/fee_lane.circom", 75, "signal cap <== maxLtBase.out * (fee_max - base) + base;")
    pin("circuits/v3/lib/fee_lane.circom", 76, "component capR = Num2Bits(64);")
    pin("circuits/v3/lib/fee_lane.circom", 82, "signal lo <== minLtCap.out * (fee_min - cap) + cap;")
    pin("circuits/v3/lib/fee_lane.circom", 83, "component loR = Num2Bits(64);")
    pin("circuits/v3/lib/fee_lane.circom", 92, "signal useLo <== qLtLo.out;")
    pin("circuits/v3/lib/fee_lane.circom", 93, "signal useHi <== (1 - qLtLo.out) * capLtQ.out;")
    pin("circuits/v3/lib/fee_lane.circom", 94, "signal useQ <== (1 - qLtLo.out) * (1 - capLtQ.out);")
    pin("circuits/v3/lib/fee_lane.circom", 102, "fee <== (1 - z.out) * clamped;")
    for b1 in (0, 1):
        for b2 in (0, 1):
            assert b1 + (1 - b1) * b2 + (1 - b1) * (1 - b2) == 1
    pin("circuits/v3/lib/fee_lane.circom", 104, "component feeR = Num2Bits(64);")
    pin("circuits/v3/node_modules/circomlib/circuits/comparators.circom", 98, "out <== 1-n2b.out[n];")
    # bit * (a - b) + b is a when bit = 1 and b when bit = 0, for every field a, b.
    for a, b in ((0, 0), (1, 5), (U(64) - 1, 0), (3, U(64) - 1)):
        assert (1 * (a - b) + b) % P == a
        assert (0 * (a - b) + b) % P == b
    prove(
        "v3-lib-fee_lane-FeeLane-L70",
        "DivRem(64) already ranges q to 64 bits (divrem.circom:26-27), so qR repeats it",
    )
    prove(
        "v3-lib-fee_lane-FeeLane-L76",
        "cap = bit*(fee_max - base) + base equals fee_max or base, and both are ranged to 64 bits",
    )
    prove(
        "v3-lib-fee_lane-FeeLane-L83",
        "lo = bit*(fee_min - cap) + cap equals fee_min or cap, and both are under 2^64 once cap is",
    )
    prove(
        "v3-lib-fee_lane-FeeLane-L104",
        "fee is 0 or clamped, and clamped is one of lo, cap, q, each ranged to 64 bits",
    )
    pin("circuits/v3/lib/fee_lane.circom", 107, "signal feeScaled <== fee * 10000;")
    pin("circuits/v3/lib/fee_lane.circom", 108, "signal rateCap <== base * bpsMax;")
    pin("circuits/v3/lib/fee_lane.circom", 109, "component feeScaledR = Num2Bits(78);")
    pin("circuits/v3/lib/fee_lane.circom", 111, "component rateCapR = Num2Bits(78);")
    assert 10000 * (U(64) - 1) < U(78)
    assert 1000 * (U(64) - 1) < U(78)
    prove(
        "v3-lib-fee_lane-FeeLane-L109",
        "fee < 2^64 so fee * 10000 < 2^78",
    )
    prove(
        "v3-lib-fee_lane-FeeLane-L111",
        "base < 2^64 and MAX_FEE_BPS is 1000, so base * 1000 < 2^74 < 2^78",
    )


def ecdh_and_add():
    pin("circuits/v3/lib/ecdh_blind.circom", 40, "nonzero.out === 0;")
    pin("circuits/v3/lib/ecdh_blind.circom", 66, "d3.xout === pubX;")
    pin("circuits/v3/lib/ecdh_blind.circom", 67, "d3.yout === pubY;")
    pin("circuits/v3/lib/ecdh_blind.circom", 18, "zx.out * zy.out === 0;")
    pin("circuits/v3/lib/ecdh_blind.circom", 74, "eId.x <== Ex;")
    assert on_curve(0, 1)
    # NotIdentity rejects (0, 1): both IsZero outputs are 1, and their product is constrained to 0.
    assert (1 * 1) % P != 0
    # 0*G is the identity in the group, so e = 0 makes E the point NotIdentity(E) already refuses.
    assert gcd(8, L) == 1 and L % 2 == 1
    base = (
        5299619240641551281634865583518297030282874472190772894086521144482721001553,
        16950150798460657717958625567821834550301663161624707787222815936182638968203,
    )
    assert on_curve(*base)
    neg = ((-base[0]) % P, base[1])
    assert on_curve(*neg)
    assert ed_add(base, neg) == (0, 1)
    # Given y, the curve fixes x^2. Both signs satisfy it, and negation stays in the subgroup
    # because the subgroup is a group and 8 is invertible mod l, so 8*(-P') = -(8*P').
    y = base[1]
    coef = (A_ED - D_ED * y * y) % P
    assert coef != 0
    x2 = (1 - y * y) * pow(coef, -1, P) % P
    assert pow(base[0], 2, P) == x2
    assert pow(neg[0], 2, P) == x2
    prove(
        "v3-lib-ecdh_blind-EcdhBlind-L40",
        "e = 0 makes E the identity (0, 1), which NotIdentity(E) at ecdh_blind.circom:73-75 already refuses",
    )
    prove(
        "v3-lib-ecdh_blind-EcdhBlind-L66",
        "with y pinned and the curve check kept, x is ± the doubled x, and both signs are subgroup points because negation is (-x, y) and 8 is invertible mod l",
    )

    pin("circuits/v3/lib/escalarmul_safe.circom", 26, "sameX.out * (1 - sameY.out) === 0;")
    pin("circuits/v3/lib/escalarmul_safe.circom", 30, "lamda * dx === dy;")
    pin("circuits/v3/lib/escalarmul_safe.circom", 31, "sameX.out * lamda === 0;")
    pin("circuits/v3/lib/escalarmul_safe.circom", 40, "out[0] <== addX + sameX.out * (dbl.out[0] - addX);")
    pin("circuits/v3/lib/escalarmul_safe.circom", 41, "out[1] <== addY + sameX.out * (dbl.out[1] - addY);")
    # dx = 0 and lamda*dx === dy force dy = 0, so sameY = 1 and the product check holds.
    assert (0 * 5) % P == 0
    assert (1 * (1 - 1)) % P == 0
    # Output ignores the addition (and therefore lamda) exactly when sameX = 1.
    add = (11, 22)
    dbl = (33, 44)
    for same, expect in ((0, add), (1, dbl)):
        got = tuple((add[i] + same * (dbl[i] - add[i])) % P for i in (0, 1))
        assert got == tuple(x % P for x in expect)
    # Deleting lamda*dx === dy leaves lamda free when dx != 0: sameX = 0 makes sameX*lamda === 0 true
    # for every lamda, and the two lamdas below produce different sums. The witness calculator
    # recomputes the hint, so a KAT never sees it. ARG-GLUE-2-SIX.md records that as M1.
    pin("formal/circuits/ARG-GLUE-2-SIX.md", 457, "M1** deletes `lamda * dx === dy;`")
    dx, dy = 3, 9
    lamda = dy * pow(dx, -1, P) % P
    assert (lamda * dx) % P == dy
    assert (0 * dx) % P != dy
    add_x = lambda lam: (1 * lam * lam - 168698 - 1 - 4) % P
    assert add_x(lamda) != add_x(0)
    prove(
        "v3-lib-escalarmul_safe-MontgomeryAddSafe-L26",
        "dx = 0 and lamda*dx === dy force dy = 0, so sameY is already 1",
    )
    detect(
        "v3-lib-escalarmul_safe-MontgomeryAddSafe-L30",
        "not implied: with dx != 0, lamda = 0 and lamda = dy/dx both pass sameX*lamda === 0 and give different sums. The witness calculator refills the hint, and ARG-GLUE-2-SIX §8 M1 records the outputs undetermined",
    )
    prove(
        "v3-lib-escalarmul_safe-MontgomeryAddSafe-L31",
        "when sameX = 1 the output is the doubling, so lamda does not reach out; when sameX = 0 the product is 0 for every lamda",
    )


def cap_spend():
    pin("circuits/v4/lib/cap.circom", 140, "component spendR = U64();")
    pin("circuits/v4/lib/cap.circom", 141, "spendR.in <== spend;")
    pin("circuits/v4/joinsplit/js4c.circom", 205, "js.sumIns + publicAmount === outAmount0 + outAmount1 + lane.fee + relayer_fee;")
    pin("circuits/v4/joinsplit/js4c.circom", 208, "signal spend <== isAgent * (inAmount[0] - outAmount1);")
    pin("circuits/v4/joinsplit/js4c.circom", 123, "isAgent * (1 - stIn) === 0;")
    pin("circuits/v4/lib/joinsplit_c.circom", 44, "stOn * inAmount[1] === 0;")
    pin("circuits/v4/joinsplit/js4c.circom", 169, "(1 - withdraw) * publicAmount === 0;")
    pin("circuits/v4/joinsplit/js4c.circom", 171, "withdraw * (publicAmount + wd) === 0;")
    pin("circuits/v4/joinsplit/js4c.circom", 172, "base === wd;")
    pin("circuits/v3/lib/note.circom", 14, "component amt = U64();")
    pin("circuits/v3/lib/fee_lane.circom", 47, "component baseR = Num2Bits(64);")
    pin("circuits/v3/lib/fee_lane.circom", 104, "component feeR = Num2Bits(64);")
    pin("circuits/v4/joinsplit/js4c.circom", 202, "component rf = Range(64);")
    # in0, out0, out1, fee, relayer, wd each lie in [0, 2^64). Four of them sum to less than p,
    # so the conservation equation does not wrap. spend = in0 - out1 is then in [0, 2^64).
    assert 4 * (U(64) - 1) < P

    def spend_for(in0, out0, out1, fee, relayer, wd, withdraw):
        public = 0 if withdraw == 0 else (-wd) % P
        left = (in0 + public) % P
        right = (out0 + out1 + fee + relayer) % P
        assert left == right
        return (in0 - out1) % P

    corners = [0, 1, U(64) - 1, 10_000]
    for in0 in corners:
        for out1 in corners:
            for wd in (0, U(64) - 1):
                for withdraw in (0, 1):
                    # Pick out0, fee, relayer so conservation holds in-range, or skip if it cannot.
                    rest = in0 - wd * withdraw - out1
                    if rest < 0 or rest >= U(64):
                        continue
                    got = spend_for(in0, rest, out1, 0, 0, wd, withdraw)
                    assert 0 <= got < U(64)
    prove(
        "v4-lib-cap-CapStep-L140",
        "in agent mode spend = in0 - out1 and conservation writes that as out0 + fee + relayer + wd, each a u64, and the sum of four u64s is below p so it cannot wrap; the sum equals in0 - out1 < 2^64. Outside agent mode spend is 0",
    )


def now_s():
    pin("circuits/v4/loan_action/loan_action.circom", 282, "component nowR = Range(64);")
    pin("circuits/v4/loan_action/loan_action.circom", 283, "nowR.in <== now_s;")
    pin("circuits/v4/loan_action/loan_action.circom", 494, "signal maturityNew <== now_s + intr.term_s;")
    pin("circuits/v4/loan_action/loan_action.circom", 495, "component matR = Range(64);")
    pin("circuits/v4/loan_action/loan_action.circom", 688, "due.time_s <== sHB * (expiryNew - now_s) + now_s;")
    pin("circuits/v4/lib/health_parts.circom", 59, "component tB = Num2Bits(64);")
    pin("circuits/v4/lib/health_parts.circom", 60, "tB.in <== time_s;")
    pin("circuits/v3/lib/interest.circom", 61, "component termSBits = Num2Bits(23);")
    pin("circuits/v4/loan_action/loan_action.circom", 292, "component hbAtR = Range(64);")
    pin("circuits/v4/loan_action/loan_action.circom", 296, "component gapR = Num2Bits(32);")
    pin("circuits/v4/loan_action/loan_action.circom", 910, "component hbGap = LessEqThan(65);")
    pin("circuits/v4/loan_action/loan_action.circom", 911, "hbGap.in[0] <== hb_at_s + hb_gap_s;")
    pin("circuits/v4/loan_action/loan_action.circom", 913, "sHB * (4 - hbLo.out - hbHi.out - hbLater.out - hbGap.out) === 0;")
    # sHB = 0: time_s = now_s, and DeadlineEarly's Num2Bits(64) remains.
    # sHB = 1: matR and term_s < 2^23 leave only now_s < 2^64 or now_s > p - 2^23.
    # hbGap requires LessEqThan(65)(hb_at + gap, now_s) = 1. hb_at < 2^64 and gap < 2^32,
    # so the sum A is < 2^65. For every now in (p - 2^23, p) the representative
    # (A - now - 1 + 2^65) mod p is at least 2^65, so the comparator is 0.
    A_hi = U(64) + U(32) - 2
    assert A_hi + U(65) < P
    for A in (0, A_hi):
        at_top = (A - (P - 1) - 1 + U(65)) % P
        at_bot = (A - (P - U(23) + 1) - 1 + U(65)) % P
        assert at_top == A + U(65) >= U(65)
        assert at_bot >= U(65)
        assert not less_eq_out_is_one(65, A, P - 1)
        assert not less_eq_out_is_one(65, A, P - U(23) + 1)
    prove(
        "v4-loan_action-loan_action-LoanAction-L282",
        "when the action is not HEARTBEAT, DeadlineEarly ranges time_s = now_s to 64 bits. On HEARTBEAT, matR and term_s < 2^23 leave only now_s > p - 2^23 as an out-of-range candidate, and hbGap's LessEqThan(65) rejects every such now_s",
    )


def fee_flat_wires():
    pin("circuits/v3/lib/fee_flat.circom", 37, "on * (1 - on) === 0;")
    pin("circuits/v3/lib/fee_flat.circom", 38, "q === 0;")
    pin("circuits/v3/lib/fee_flat.circom", 39, "r === 0;")
    pin("circuits/v3/lib/fee_flat.circom", 50, "component bpsMaxB = Num2Bits(14);")
    pin("circuits/v4/loan_action/loan_action.circom", 248, "var lockLoan = sSETTLE + sREFI_SETTLE;")
    pin("circuits/v4/loan_action/loan_action.circom", 563, "signal reclaimOn <== sRECLAIM * early.out;")
    pin("circuits/v4/loan_action/loan_action.circom", 568, "lane.on <== lockLoan + sREPAY + reclaimOn;")
    pin("circuits/v4/loan_action/loan_action.circom", 579, "lane.q <== 0;")
    pin("circuits/v4/loan_action/loan_action.circom", 580, "lane.r <== 0;")
    # The three summands are distinct selectors (reclaimOn is sRECLAIM times a bit), so on is 0 or 1.
    selectors = {
        "sSETTLE": 2,
        "sREFI_SETTLE": 10,
        "sREPAY": 3,
        "sRECLAIM": 14,
    }
    assert len(set(selectors.values())) == 4
    for bit in (0, 1):
        assert (bit * (1 - bit)) % P == 0
    assert 1000 < U(14)
    prove(
        "v3-lib-fee_flat-FeeFlat-L37",
        "loan_action feeds on = lockLoan + sREPAY + reclaimOn, three distinct action selectors, so on is already 0 or 1",
    )
    prove(
        "v3-lib-fee_flat-FeeFlat-L38",
        "of the four R3 mains only loan_action reaches FeeFlat, and it wires lane.q <== 0, which is the same constraint. The v3 mains sale_settle, loan_refi, loan_settle, reclaim and loan_repay wire lane.q <== q from a private input used nowhere else; they are not R3 mains",
    )
    prove(
        "v3-lib-fee_flat-FeeFlat-L39",
        "of the four R3 mains only loan_action reaches FeeFlat, and it wires lane.r <== 0, which is the same constraint. The v3 mains sale_settle, loan_refi, loan_settle, reclaim and loan_repay wire lane.r <== r from a private input used nowhere else; they are not R3 mains",
    )
    prove(
        "v3-lib-fee_flat-FeeFlat-L50",
        "bpsMax is MAX_FEE_BPS() = 1000 < 2^14",
    )
    pin("circuits/v3/lib/fee_flat.circom", 41, "component baseR = Num2Bits(64);")
    pin("circuits/v3/lib/fee_flat.circom", 43, "component minR = Num2Bits(64);")
    pin("circuits/v3/lib/fee_flat.circom", 61, "fee <== live * fee_min;")
    pin("circuits/v3/lib/fee_flat.circom", 63, "signal feeScaled <== fee * 10000;")
    pin("circuits/v3/lib/fee_flat.circom", 64, "signal rateCap <== base * bpsMax;")
    pin("circuits/v3/lib/fee_flat.circom", 65, "component feeScaledR = Num2Bits(78);")
    pin("circuits/v3/lib/fee_flat.circom", 67, "component rateCapR = Num2Bits(78);")
    assert 10000 * (U(64) - 1) < U(78)
    assert 1000 * (U(64) - 1) < U(78)
    prove(
        "v3-lib-fee_flat-FeeFlat-L65",
        "fee = live * fee_min with live in {0,1} and fee_min < 2^64, so fee * 10000 < 2^78",
    )
    prove(
        "v3-lib-fee_flat-FeeFlat-L67",
        "base < 2^64 and bpsMax = 1000, so base * 1000 < 2^78",
    )


def library_bounds():
    pin("circuits/v3/lib/interest.circom", 36, "signal rateMax <== 10000;")
    pin("circuits/v3/lib/interest.circom", 37, "component rateMaxB = Num2Bits(14);")
    pin("circuits/v3/lib/interest.circom", 46, "signal termMax <== 7776000000;")
    pin("circuits/v3/lib/interest.circom", 47, "component termMaxB = Num2Bits(64);")
    pin("circuits/v3/lib/interest.circom", 54, "signal den1 <== 1000;")
    pin("circuits/v3/lib/interest.circom", 55, "component den1B = Num2Bits(64);")
    pin("circuits/v3/lib/interest.circom", 57, "component qTermB = Num2Bits(64);")
    pin("circuits/v3/lib/interest.circom", 59, "component rTermB = Num2Bits(64);")
    pin("circuits/v3/lib/interest.circom", 61, "component termSBits = Num2Bits(23);")
    pin("circuits/v3/lib/interest.circom", 62, "termSBits.in <== q_term;")
    pin("circuits/v3/lib/interest.circom", 75, "signal den2 <== 315360000000;")
    pin("circuits/v3/lib/interest.circom", 76, "component den2B = Num2Bits(96);")
    pin("circuits/v3/lib/interest.circom", 78, "component qIntrB = Num2Bits(96);")
    pin("circuits/v3/lib/interest.circom", 80, "component rIntrB = Num2Bits(96);")
    pin("circuits/v3/lib/divrem.circom", 28, "component r64 = Num2Bits(64);")
    pin("circuits/v3/lib/divrem.circom", 48, "component q96 = Num2Bits(96);")
    pin("circuits/v3/lib/divrem.circom", 50, "component r96 = Num2Bits(96);")
    assert 10000 < U(14)
    assert 7776000000 < U(64)
    assert 1000 < U(64)
    assert 315360000000 < U(96)
    assert U(23) <= U(64)
    prove("v3-lib-interest-Interest-L37", "rateMax is the constant 10000 < 2^14")
    prove("v3-lib-interest-Interest-L47", "termMax is the constant 7776000000 < 2^64")
    prove("v3-lib-interest-Interest-L55", "den1 is the constant 1000 < 2^64")
    prove("v3-lib-interest-Interest-L57", "q_term is also Num2Bits(23), which is tighter than Num2Bits(64)")
    prove("v3-lib-interest-Interest-L59", "DivRem(64) ranges the same r to 64 bits")
    prove("v3-lib-interest-Interest-L76", "den2 is the constant 315360000000 < 2^96")
    prove("v3-lib-interest-Interest-L78", "DivRem(96) ranges the same q to 96 bits")
    prove("v3-lib-interest-Interest-L80", "DivRem(96) ranges the same r to 96 bits")

    for rel, lines in (
        (
            "circuits/v3/lib/value.circom",
            {
                "ValueAt": (60, 61, 76, 77, 79, 80, 86),
                "CollFor": (151, 152, 167, 168, 170, 171, 177),
            },
        ),
    ):
        pin(rel, 60, "signal decMax <== 18;")
        pin(rel, 61, "component decMaxB = Num2Bits(5);")
        pin(rel, 76, "signal cPlus <== c_dec + expo;")
        pin(rel, 77, "component cPlusB = Num2Bits(6);")
        pin(rel, 79, "signal sumMax <== 36;")
        pin(rel, 80, "component sumMaxB = Num2Bits(6);")
        pin(rel, 54, "component decC = Num2Bits(5);")
        pin(rel, 58, "component decE = Num2Bits(5);")
        pin(rel, 56, "component decL = Num2Bits(5);")
        pin(rel, 86, "component l6 = Num2Bits(6);")
        pin(rel, 151, "signal decMax <== 18;")
        pin(rel, 152, "component decMaxB = Num2Bits(5);")
        pin(rel, 167, "signal cPlus <== c_dec + expo;")
        pin(rel, 168, "component cPlusB = Num2Bits(6);")
        pin(rel, 170, "signal sumMax <== 36;")
        pin(rel, 171, "component sumMaxB = Num2Bits(6);")
        pin(rel, 145, "component decC = Num2Bits(5);")
        pin(rel, 149, "component decE = Num2Bits(5);")
        pin(rel, 147, "component decL = Num2Bits(5);")
        pin(rel, 177, "component l6 = Num2Bits(6);")
    assert 18 < U(5) and 36 < U(6)
    assert (U(5) - 1) + (U(5) - 1) < U(6)
    assert U(5) <= U(6)
    prove("v3-lib-value-ValueAt-L61", "decMax is the constant 18 < 2^5")
    prove("v3-lib-value-ValueAt-L80", "sumMax is the constant 36 < 2^6")
    prove("v3-lib-value-ValueAt-L77", "cPlus = c_dec + expo and both are Num2Bits(5), so the sum is < 2^6")
    prove("v3-lib-value-ValueAt-L86", "l_dec is already Num2Bits(5), so Num2Bits(6) of it accepts every remaining witness")
    prove("v3-lib-value-CollFor-L152", "decMax is the constant 18 < 2^5")
    prove("v3-lib-value-CollFor-L171", "sumMax is the constant 36 < 2^6")
    prove("v3-lib-value-CollFor-L168", "cPlus = c_dec + expo and both are Num2Bits(5), so the sum is < 2^6")
    prove("v3-lib-value-CollFor-L177", "l_dec is already Num2Bits(5), so Num2Bits(6) of it accepts every remaining witness")

    pin("circuits/v3/lib/value.circom", 183, "signal upShift <== scale.out * (cPlus - l_dec);")
    pin("circuits/v3/lib/value.circom", 184, "signal downShift <== (1 - scale.out) * (l_dec - cPlus);")
    pin("circuits/v3/lib/value.circom", 185, "component upB = Num2Bits(6);")
    pin("circuits/v3/lib/value.circom", 187, "component downB = Num2Bits(6);")
    pin("circuits/v3/lib/value.circom", 180, "component scale = LessEqThan(6);")
    # cPlus and l_dec stay under 2^6 (cPlusB, l6). scale = 1 means l_dec <= cPlus, so the
    # difference is in 0..63 and upShift equals it; scale = 0 forces upShift = 0. downShift swaps them.
    assert (U(6) - 1) < U(6)
    for bit, c_plus, l_dec in ((0, 0, 0), (1, 10, 3), (0, 3, 10), (1, 63, 63), (1, 63, 0)):
        up = (bit * (c_plus - l_dec)) % P
        down = ((1 - bit) * (l_dec - c_plus)) % P
        if bit == 1:
            assert 0 <= c_plus - l_dec < U(6)
            assert up == c_plus - l_dec
            assert down == 0
        elif l_dec >= c_plus:
            assert up == 0
            assert 0 <= l_dec - c_plus < U(6)
            assert down == l_dec - c_plus
    prove(
        "v3-lib-value-CollFor-L185",
        "upShift is 0, or cPlus - l_dec when LessEqThan says l_dec <= cPlus; both inputs stay under 2^6, so the difference does too",
    )
    prove(
        "v3-lib-value-CollFor-L187",
        "downShift is the same difference on the other arm, so it stays under 2^6",
    )

    pin("circuits/v3/lib/value.circom", 236, "signal bpsMax <== 10000;")
    pin("circuits/v3/lib/value.circom", 237, "component bpsMaxB = Num2Bits(14);")
    pin("circuits/v3/lib/value.circom", 230, "component vB = Num2Bits(188);")
    pin("circuits/v3/lib/value.circom", 232, "component owedB = Num2Bits(64);")
    pin("circuits/v3/lib/value.circom", 234, "component bpsB = Num2Bits(14);")
    pin("circuits/v3/lib/value.circom", 244, "signal left <== owed * 10000;")
    pin("circuits/v3/lib/value.circom", 245, "signal right <== v * liq_bps;")
    pin("circuits/v3/lib/value.circom", 246, "component leftB = Num2Bits(202);")
    pin("circuits/v3/lib/value.circom", 248, "component rightB = Num2Bits(202);")
    assert 10000 * (U(64) - 1) < U(202)
    assert (U(188) - 1) * (U(14) - 1) < U(202)
    assert 10000 < U(14)
    prove("v3-lib-value-OverLine-L237", "bpsMax is the constant 10000 < 2^14")
    prove("v3-lib-value-OverLine-L246", "owed < 2^64 so owed * 10000 < 2^78 < 2^202")
    prove("v3-lib-value-OverLine-L248", "v < 2^188 and liq_bps < 2^14, and (2^188 - 1)*(2^14 - 1) < 2^202")

    pin("circuits/v4/lib/health_parts.circom", 29, "signal cap <== 10000;")
    pin("circuits/v4/lib/health_parts.circom", 30, "component capB = Num2Bits(14);")
    pin("circuits/v4/lib/health_parts.circom", 64, "component dB = Num2Bits(65);")
    pin("circuits/v4/lib/health_parts.circom", 63, "signal deadline <== maturity_s + GRACE_S();")
    pin("circuits/v4/lib/health_parts.circom", 61, "component mB = Num2Bits(64);")
    pin("circuits/v4/lib/health_parts.circom", 66, "component t65 = Num2Bits(65);")
    pin("circuits/v4/lib/health_parts.circom", 12, "return 300;")
    pin("circuits/v4/lib/health_parts.circom", 86, "signal sum <== a + b;")
    pin("circuits/v4/lib/health_parts.circom", 87, "component sumB = Num2Bits(15);")
    pin("circuits/v4/lib/health_parts.circom", 82, "component aB = Num2Bits(14);")
    pin("circuits/v4/lib/health_parts.circom", 84, "component bB = Num2Bits(14);")
    assert 10000 < U(14)
    assert (U(64) - 1) + 300 < U(65)
    assert (U(14) - 1) + (U(14) - 1) < U(15)
    prove("v4-lib-health_parts-Bps10k-L30", "cap is the constant 10000 < 2^14")
    prove(
        "v4-lib-health_parts-DeadlineEarly-L64",
        "maturity_s < 2^64 and GRACE_S is 300, so their sum is < 2^65",
    )
    prove(
        "v4-lib-health_parts-DeadlineEarly-L66",
        "time_s is already Num2Bits(64), so Num2Bits(65) of it accepts every remaining witness",
    )
    prove(
        "v4-lib-health_parts-RateSumLe-L87",
        "a and b are each Num2Bits(14), so a + b < 2^15",
    )


LA = "circuits/v4/loan_action/loan_action.circom"
VAL = "circuits/v3/lib/value.circom"
INTR = "circuits/v3/lib/interest.circom"
DIV = "circuits/v3/lib/divrem.circom"
FLAT = "circuits/v3/lib/fee_flat.circom"
PARTS = "circuits/v4/lib/health_parts.circom"
LOCK = "circuits/v4/lib/lock_v4.circom"
# The action selectors of loan_action.circom:227-243, by index into s[].
SEL = {"OPEN": 1, "SETTLE": 2, "REPAY": 3, "HB": 5, "LIQ": 7, "DEF": 8, "REFI_SETTLE": 10, "RECLAIM": 14, "FAULT": 16}


def distinct(*groups):
    """Sums of selectors over disjoint index sets are 0 or 1 and never 1 together (selSum === 1)."""
    flat = [SEL[name] for group in groups for name in group]
    assert len(flat) == len(set(flat)), groups


def interest_in_range():
    pin(INTR, 31, "component pb = Num2Bits(64);")
    pin(INTR, 34, "component rb = Num2Bits(14);")
    pin(INTR, 42, "rle.out === 1;")
    pin(INTR, 44, "component tb = Num2Bits(64);")
    pin(INTR, 52, "maxT.out === 1;")
    pin(INTR, 64, "component d1 = DivRem(64);")
    pin(INTR, 65, "d1.num <== term_ms;")
    pin(INTR, 66, "d1.den <== den1;")
    pin(INTR, 67, "d1.q <== q_term;")
    pin(INTR, 68, "d1.r <== r_term;")
    pin(INTR, 69, "term_s <== q_term;")
    pin(INTR, 71, "signal t1 <== principal * rate_bps;")
    pin(INTR, 72, "signal num <== t1 * term_s;")
    pin(INTR, 73, "signal numAdj <== num + 315360000000 - 1;")
    pin(INTR, 83, "component d2 = DivRem(96);")
    pin(INTR, 84, "d2.num <== numAdj;")
    pin(INTR, 85, "d2.den <== den2;")
    pin(INTR, 86, "d2.q <== q_intr;")
    pin(INTR, 89, "owed <== principal + q_intr;")
    pin(INTR, 90, "component ob = Num2Bits(64);")
    pin(DIV, 23, "num === q * den + r;")
    pin(DIV, 30, "component d64 = Num2Bits(64);")
    pin(DIV, 54, "component lt96 = LessThan(96);")
    pin(DIV, 57, "lt96.out === 1;")
    year = 315360000000
    rate_term = 10000 * (U(23) - 1)
    # principal = owed - q_intr in the field, with owed in [0, 2^64) and q_intr in [0, 2^96). Call that integer x.
    # numAdj = x*rate*term_s + year - 1 and q_intr*year + r_intr differ by less than p, so they are equal integers.
    assert U(96) * rate_term + U(64) * rate_term + U(96) * year + 2 * year < P
    # x <= -1 puts the left side at or under year - 1, while q_intr = owed - x >= -x >= 1 puts the right at or over year.
    for x in (-1, -(U(96) - 1)):
        for rt in (0, 1, rate_term):
            assert x * rt + year - 1 <= year - 1 < -x * year
    prove(
        "v3-lib-interest-Interest-L31",
        "owed = principal + q_intr is ranged to 64 bits (interest.circom:89-91) and q_intr to 96 (divrem.circom:48-49), so principal is owed - q_intr. A negative value x makes numAdj = x*rate*term_s + 315360000000 - 1 at most 315360000000 - 1, while q_intr >= -x >= 1 makes q_intr*315360000000 + r_intr at least 315360000000 (divrem.circom:23), and neither side wraps",
    )
    assert (U(23) - 1) * 1000 + 999 < U(64)
    prove(
        "v3-lib-interest-Interest-L44",
        "DivRem(64) forces term_ms = q_term*1000 + r_term with r_term < 1000 (interest.circom:64-68, divrem.circom:23, :28-35) and q_term is under 2^23 (interest.circom:61-62), so term_ms is under 2^33",
    )
    assert (U(64) - 1) * 1000 + 999 < P
    assert 7776000000 // 1000 < U(23)
    prove(
        "v3-lib-interest-Interest-L61",
        "term_ms <= 7776000000 (interest.circom:44-52) and term_ms = q_term*1000 + r_term with q_term under 2^64 and no wrap (divrem.circom:23, :26-27), so q_term <= 7776000 < 2^23",
    )


def fee_flat_in_loan_action():
    pin(LA, 225, "selSum === 1;")
    pin(LA, 249, "var lockOn = lockLoan + sRECLAIM;")
    pin(LA, 564, "signal baseLock <== lockOn * lockAmt;")
    pin(LA, 565, "signal baseRepay <== sREPAY * owed;")
    pin(LA, 569, "lane.base <== baseLock + baseRepay;")
    pin(LA, 532, "lock.amount <== lockAmt;")
    pin(LOCK, 21, "component amt = U64();")
    pin(LOCK, 22, "amt.in <== amount;")
    pin("circuits/v3/lib/range.circom", 14, "component r = Range(64);")
    pin(LA, 673, "overE.owed <== owed;")
    pin(VAL, 232, "component owedB = Num2Bits(64);")
    pin(VAL, 233, "owedB.in <== owed;")
    distinct(("SETTLE", "REFI_SETTLE", "RECLAIM"), ("REPAY",))
    prove(
        "v3-lib-fee_flat-FeeFlat-L41",
        "loan_action feeds base = lockOn*lockAmt + sREPAY*owed (loan_action.circom:564-565, :569), so base is 0, lockAmt or owed. LockV4 ranges lockAmt to 64 bits (loan_action.circom:532, lock_v4.circom:21-22) and OverLine ranges owed to 64 bits (loan_action.circom:673, value.circom:232-233)",
    )
    pin(LA, 570, "lane.fee_bps <== fee_bps;")
    pin(LA, 697, "rates.a <== fee_bps;")
    pin(FLAT, 47, "component bpsR = Num2Bits(14);")
    pin(FLAT, 48, "bpsR.in <== fee_bps;")
    pin(PARTS, 83, "aB.in <== a;")
    prove(
        "v3-lib-fee_flat-FeeFlat-L47",
        "loan_action feeds the same fee_bps to RateSumLe (loan_action.circom:570, :697), whose aB ranges it to 14 bits (health_parts.circom:82-83). Twin of RateSumLe-L82: each argument rests on the other check staying",
    )
    prove(
        "v4-lib-health_parts-RateSumLe-L82",
        "loan_action feeds the same fee_bps to FeeFlat (loan_action.circom:570, :697), whose bpsR ranges it to 14 bits (fee_flat.circom:47-48). Twin of FeeFlat-L47: each argument rests on the other check staying",
    )


def value_in_loan_action():
    pin(VAL, 14, "for (var i = 1; i < 37; i++) POWS[i] = POWS[i - 1] * 10;")
    pin(VAL, 23, "term[i] <== eq[i].out * POWS[i];")
    pin(VAL, 26, "sum === 1;")
    pin(VAL, 30, "out <== acc;")
    pin(VAL, 66, "leC.out === 1;")
    pin(VAL, 70, "leL.out === 1;")
    pin(VAL, 74, "leE.out === 1;")
    pin(VAL, 85, "cPlusLe.out === 1;")
    pin(VAL, 89, "component up = LessEqThan(6);")
    pin(VAL, 90, "up.in[0] <== cPlus;")
    pin(VAL, 91, "up.in[1] <== l_dec;")
    pin(VAL, 93, "component powL = Pow10(18);")
    pin(VAL, 94, "powL.e <== l_dec;")
    pin(VAL, 95, "component powD = Pow10(36);")
    pin(VAL, 96, "powD.e <== cPlus;")
    pin(VAL, 157, "leC.out === 1;")
    pin(VAL, 161, "leL.out === 1;")
    pin(VAL, 165, "leE.out === 1;")
    pin(VAL, 176, "cPlusLe.out === 1;")
    pin(VAL, 190, "component powUp = Pow10(36);")
    pin(VAL, 191, "powUp.e <== upShift;")
    pin(VAL, 192, "component powDown = Pow10(18);")
    pin(VAL, 193, "powDown.e <== downShift;")
    # Those four are every Pow10 the R3 mains build.
    for rel in sorted((ROOT / "circuits").glob("v[34]/*/*.circom")):
        made = rel.read_text().count("= Pow10(")
        assert made == (4 if rel.name == "value.circom" else 0) or rel.parent.name == "picus", rel
    # An exponent in 0..maxE matches exactly one IsEqual. Every exponent fed is in that range:
    # l_dec <= 18, cPlus <= 36, upShift = cPlus - l_dec when l_dec <= cPlus, downShift = l_dec - cPlus otherwise.
    for l_dec in range(19):
        for c_plus in range(37):
            up, down = (c_plus - l_dec, 0) if l_dec <= c_plus else (0, l_dec - c_plus)
            assert 0 <= up <= 36 and 0 <= down <= 18
    prove(
        "v3-lib-value-Pow10-L26",
        "every exponent loan_action feeds a Pow10(maxE) is already in 0..maxE, so exactly one IsEqual is 1: l_dec <= 18 (value.circom:67-70, :94), cPlus <= 36 (:82-85, :96), and CollFor's upShift <= 36 and downShift <= 18 (:158-161, :173-176, :180-184, :191, :193)",
    )

    for n in (648, 656, 713):
        pin(LA, n, "c_dec <== c_dec;")
        pin(LA, n + 1, "l_dec <== l_dec;")
        pin(LA, n + 2, "expo <== expo;")
    pin(LA, 645, "component spot = ValueAt();")
    pin(LA, 653, "component ema = ValueAt();")
    pin(LA, 710, "component collFor = CollFor();")
    names = ("c_dec", "l_dec", "expo")
    for k, name in enumerate(names):
        at_value, at_coll = 54 + 2 * k, 145 + 2 * k
        pin(VAL, at_value, "= Num2Bits(5);")
        pin(VAL, at_value + 1, f".in <== {name};")
        pin(VAL, at_coll, "= Num2Bits(5);")
        pin(VAL, at_coll + 1, f".in <== {name};")
        prove(
            f"v3-lib-value-ValueAt-L{at_value}",
            f"loan_action feeds spot, ema and collFor the same {name} (loan_action.circom:648-650, :656-658, :713-715), and CollFor ranges it to 5 bits (value.circom:{at_coll}-{at_coll + 1}). Twin of CollFor-L{at_coll}: each argument rests on the other check staying",
        )
        prove(
            f"v3-lib-value-CollFor-L{at_coll}",
            f"loan_action feeds spot, ema and collFor the same {name} (loan_action.circom:648-650, :656-658, :713-715), and ValueAt ranges it to 5 bits (value.circom:{at_value}-{at_value + 1}). Twin of ValueAt-L{at_value}: each argument rests on the other check staying",
        )
    for k, name in enumerate(names):
        at_value, at_coll = 66 + 4 * k, 157 + 4 * k
        pin(VAL, at_value - 2, f".in[0] <== {name};")
        pin(VAL, at_value - 1, ".in[1] <== decMax;")
        pin(VAL, at_coll - 2, f".in[0] <== {name};")
        pin(VAL, at_coll - 1, ".in[1] <== decMax;")
        first = " Pow10(18) refuses an l_dec over 18 before that (value.circom:26, :93-94)." if name == "l_dec" else ""
        prove(
            f"v3-lib-value-ValueAt-L{at_value}",
            f"loan_action feeds spot, ema and collFor the same {name} (loan_action.circom:648-650, :656-658, :713-715), and CollFor holds it at or under 18 (value.circom:{at_coll - 3}-{at_coll}).{first} Twin of CollFor-L{at_coll}: each argument rests on the other check staying",
        )
        prove(
            f"v3-lib-value-CollFor-L{at_coll}",
            f"loan_action feeds spot, ema and collFor the same {name} (loan_action.circom:648-650, :656-658, :713-715), and ValueAt holds it at or under 18 (value.circom:{at_value - 3}-{at_value}). Twin of ValueAt-L{at_value}: each argument rests on the other check staying",
        )
    assert 18 + 18 <= 36
    prove(
        "v3-lib-value-ValueAt-L85",
        "c_dec <= 18 and expo <= 18 (value.circom:63-66, :71-74), so cPlus = c_dec + expo <= 36",
    )
    prove(
        "v3-lib-value-CollFor-L176",
        "c_dec <= 18 and expo <= 18 (value.circom:154-157, :162-165), so cPlus = c_dec + expo <= 36",
    )

    pin(LA, 446, "coll.collAmt <== collAmt;")
    pin(LA, 646, "spot.amount <== collAmt;")
    pin(LA, 654, "ema.amount <== collAmt;")
    pin(LA, 720, "capped.b <== collAmt;")
    pin(LOCK, 59, "component amt = U64();")
    pin(LOCK, 60, "amt.in <== collAmt;")
    pin(VAL, 98, "component amtB = Num2Bits(64);")
    pin(VAL, 99, "amtB.in <== amount;")
    pin(VAL, 266, "component bB = Num2Bits(184);")
    pin(VAL, 267, "bB.in <== b;")
    assert U(64) <= U(184)
    prove(
        "v3-lib-value-ValueAt-L98",
        "loan_action feeds collAmt to spot, ema and CollLockNote (loan_action.circom:446, :646, :654), whose U64 ranges it to 64 bits (lock_v4.circom:59-60). Twin of CollLockNote-L59: each argument rests on the other check staying",
    )
    prove(
        "v4-lib-lock_v4-CollLockNote-L59",
        "loan_action feeds collAmt to CollLockNote, spot and ema (loan_action.circom:446, :646, :654), and ValueAt ranges it to 64 bits (value.circom:98-99). Twin of ValueAt-L98: each argument rests on the other check staying",
    )
    prove(
        "v3-lib-value-Min184-L266",
        "capped.b is collAmt (loan_action.circom:720), which CollLockNote and ValueAt each range to 64 bits (lock_v4.circom:59-60, value.circom:98-99)",
    )

    pin(LA, 253, "var priced = sLIQ + sDEF;")
    pin(LA, 268, "var openish = sOPEN + lockLoan;")
    pin(LA, 298, "component pDownR = Range(64);")
    pin(LA, 300, "component pUpSpotR = Range(64);")
    pin(LA, 301, "pUpSpotR.in <== pUpSpot;")
    pin(LA, 302, "component pUpEmaR = Range(64);")
    pin(LA, 306, "floorPubR[i] = Range(64);")
    pin(LA, 636, "hbK1.out + hbK4.out + hbK8.out === 1;")
    pin(LA, 640, "signal floorSel <== floorA + floorB + floorC;")
    pin(LA, 642, "signal priceDown <== openish * pDown;")
    pin(LA, 643, "signal priceUp <== priced * pUpSpot;")
    pin(LA, 644, "signal priceFloor <== sHB * floorSel;")
    pin(LA, 647, "spot.price <== priceDown + priceUp + priceFloor;")
    pin(LA, 655, "ema.price <== sLIQ * pUpEma;")
    pin(VAL, 100, "component pxB = Num2Bits(64);")
    distinct(("OPEN", "SETTLE", "REFI_SETTLE"), ("LIQ", "DEF"), ("HB",))
    prove(
        "v3-lib-value-ValueAt-L100",
        "spot.price is 0, pDown, pUpSpot or one floorPub entry, picked by disjoint selectors and the one-hot hbK (loan_action.circom:636-647), and ema.price is 0 or pUpEma (:655); loan_action ranges each of those to 64 bits (:298-308)",
    )

    pin(VAL, 105, "component qB = Num2Bits(188);")
    pin(VAL, 106, "qB.in <== q;")
    pin(VAL, 125, "v <== q;")
    pin(VAL, 231, "vB.in <== v;")
    pin(LA, 668, "overS.v <== spot.v;")
    pin(LA, 672, "overE.v <== ema.v;")
    prove(
        "v3-lib-value-ValueAt-L105",
        "v is q (value.circom:125) and loan_action feeds both values to an OverLine (loan_action.circom:668, :672), whose vB ranges v to 188 bits (value.circom:230-231). Twin of OverLine-L230: each argument rests on the other check staying",
    )
    prove(
        "v3-lib-value-OverLine-L230",
        "both OverLine inputs v are a ValueAt output (loan_action.circom:668, :672), which is q (value.circom:125), ranged to 188 bits by qB (value.circom:105-106). Twin of ValueAt-L105: each argument rests on the other check staying",
    )

    pin(VAL, 111, "signal denUp <== up.out * powD.out;")
    pin(VAL, 112, "component denUpB = Num2Bits(60);")
    pin(VAL, 117, "component denB = Num2Bits(120);")
    pin(VAL, 118, "denB.in <== powD.out;")
    assert 10**18 < U(60)
    assert 10**36 < U(120)
    prove(
        "v3-lib-value-ValueAt-L112",
        "denUp is 0, or powD when cPlus <= l_dec (value.circom:89-91, :111); l_dec <= 18 (:67-70), so that powD is at most 10^18 < 2^60",
    )
    prove(
        "v3-lib-value-ValueAt-L117",
        "Pow10(36) outputs one table entry (value.circom:12-30), and the largest is 10^36 < 2^120",
    )

    pin(LA, 709, "signal seizePrice <== priced * (pUpSpot - 1) + 1;")
    pin(LA, 712, "collFor.price <== seizePrice;")
    pin(VAL, 197, "component pxB = Num2Bits(64);")
    pin(VAL, 198, "pxB.in <== price;")
    distinct(("LIQ", "DEF"))
    prove(
        "v3-lib-value-CollFor-L197",
        "collFor.price is seizePrice = priced*(pUpSpot - 1) + 1 (loan_action.circom:709, :712), which is 1 or pUpSpot, and loan_action ranges pUpSpot to 64 bits (:300-301)",
    )

    pin(VAL, 200, "component qB = Num2Bits(184);")
    pin(VAL, 201, "qB.in <== q;")
    pin(VAL, 218, "out <== q;")
    pin(VAL, 264, "component aB = Num2Bits(184);")
    pin(VAL, 265, "aB.in <== a;")
    pin(LA, 719, "capped.a <== collFor.out;")
    prove(
        "v3-lib-value-CollFor-L200",
        "out is q (value.circom:218) and loan_action feeds it to Min184 (loan_action.circom:719), whose aB ranges it to 184 bits (value.circom:264-265). Twin of Min184-L264: each argument rests on the other check staying",
    )
    prove(
        "v3-lib-value-Min184-L264",
        "capped.a is collFor.out (loan_action.circom:719), which is q (value.circom:218), ranged to 184 bits by qB (value.circom:200-201). Twin of CollFor-L200: each argument rests on the other check staying",
    )

    pin(VAL, 207, "signal den <== price * powDown.out;")
    pin(VAL, 210, "component denB = Num2Bits(124);")
    assert (U(64) - 1) * 10**18 < U(124)
    prove(
        "v3-lib-value-CollFor-L210",
        "den = price * powDown.out with price under 2^64 (value.circom:197-198) and Pow10(18) at most 10^18 (:192), so den < 2^124",
    )

    pin(LA, 313, "component ltvNowR = Bps10k();")
    pin(LA, 314, "ltvNowR.in <== ltvNow;")
    pin(LA, 315, "component liqR = Bps10k();")
    pin(LA, 316, "liqR.in <== liq_bps;")
    pin(LA, 670, "overS.liq_bps <== openish * (ltvNow - liq_bps) + liq_bps;")
    pin(LA, 674, "overE.liq_bps <== liq_bps;")
    pin(PARTS, 27, "component b = Num2Bits(14);")
    pin(PARTS, 28, "b.in <== in;")
    pin(PARTS, 35, "le.out === 1;")
    pin(VAL, 242, "bpsLe.out === 1;")
    for bit, ltv, liq in ((0, 5000, 8000), (1, 5000, 8000), (1, 10000, 0)):
        assert (bit * (ltv - liq) + liq) % P == (ltv if bit else liq)
    prove(
        "v3-lib-value-OverLine-L242",
        "overS.liq_bps is ltvNow or liq_bps and overE.liq_bps is liq_bps (loan_action.circom:670, :674), and Bps10k holds each at or under 10000 (loan_action.circom:313-316, health_parts.circom:32-35)",
    )
    prove(
        "v3-lib-value-OverLine-L234",
        "overS.liq_bps is ltvNow or liq_bps and overE.liq_bps is liq_bps (loan_action.circom:670, :674), and Bps10k ranges each to 14 bits (loan_action.circom:313-316, health_parts.circom:27-28)",
    )


def health_parts_in_loan_action():
    pin(LA, 684, "signal expiryNew <== 300 * expQ;")
    pin(LA, 685, "component expQR = Num2Bits(55);")
    pin(LA, 686, "expQR.in <== expQ;")
    pin(LA, 687, "component due = DeadlineEarly();")
    assert 300 * (U(55) - 1) < U(64)
    prove(
        "v4-lib-health_parts-DeadlineEarly-L59",
        "due.time_s is now_s or expiryNew (loan_action.circom:688). nowR ranges now_s to 64 bits (:282-283), and expiryNew = 300*expQ with expQ under 2^55 (:684-686) is under 2^64. LoanAction-L282's argument reads this range when the action is not HEARTBEAT: each argument rests on the other check staying",
    )
    pin(LA, 317, "component bonusR = Bps10k();")
    pin(LA, 318, "bonusR.in <== bonus_bps;")
    pin(LA, 319, "component keeperLiqR = Bps10k();")
    pin(LA, 320, "keeperLiqR.in <== keeper_liq_bps;")
    pin(LA, 321, "component keeperDefR = Bps10k();")
    pin(LA, 322, "keeperDefR.in <== keeper_default_bps;")
    pin(LA, 693, "signal keeperA <== (sLIQ + sFAULT) * keeper_liq_bps;")
    pin(LA, 694, "signal keeperB <== sDEF * keeper_default_bps;")
    pin(LA, 695, "signal keeper_bps <== keeperA + keeperB;")
    pin(LA, 698, "rates.b <== keeper_bps;")
    pin(LA, 699, "rates.cap <== bonus_bps;")
    pin(PARTS, 85, "bB.in <== b;")
    pin(PARTS, 89, "component capB = Num2Bits(15);")
    pin(PARTS, 90, "capB.in <== cap;")
    distinct(("LIQ", "FAULT"), ("DEF",))
    assert 10000 < U(14) < U(15)
    prove(
        "v4-lib-health_parts-RateSumLe-L84",
        "rates.b is keeper_bps, which is 0, keeper_liq_bps or keeper_default_bps (loan_action.circom:693-695, :698), and Bps10k holds each at or under 10000 < 2^14 (loan_action.circom:319-322, health_parts.circom:27-35)",
    )
    prove(
        "v4-lib-health_parts-RateSumLe-L89",
        "rates.cap is bonus_bps (loan_action.circom:699), which Bps10k holds at or under 10000 < 2^15 (loan_action.circom:317-318, health_parts.circom:27-35)",
    )


def main():
    constants_and_widths()
    fee_lane_clamps()
    ecdh_and_add()
    cap_spend()
    now_s()
    fee_flat_wires()
    library_bounds()
    interest_in_range()
    fee_flat_in_loan_action()
    value_in_loan_action()
    health_parts_in_loan_action()
    ids = [i for i, _ in PROVED + DETECTED]
    if len(ids) != len(set(ids)):
        raise SystemExit("duplicate id")
    for mid, reason in PROVED:
        print(f"PROVED {mid} {reason}")
    for mid, reason in DETECTED:
        print(f"DETECTED {mid} {reason}")
    print(f"COUNT PROVED {len(PROVED)} DETECTED {len(DETECTED)}")


if __name__ == "__main__":
    main()
