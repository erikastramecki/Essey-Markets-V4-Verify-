/// The keeper's delivery point (Baby Jubjub, prime-order subgroup). Every loan action proves its new leaf's opening
/// encrypted to it (`circuits/v4/loan_action/loan_action.circom` section 17), and Move folds it into `hCtx`, so a prover
/// cannot pick another key. Testnet keeper key: the 2-of-3 threshold point K of the P3.2a DKG (keeper-dkg-p3), from
/// loan v4 on; v1-v3 keep the 2026-12-06 single key (V4-TESTNET-NOTES.md).
module essey_v4::keeper_key;

const KEEPER_X: u256 = 3115195194581566608546051051654435620638611577651266936392135122833281923383;
const KEEPER_Y: u256 = 18916649078241821902995120848256834946114800886901507603478391788132963576857;

const E_NO_KEEPER_KEY: u64 = 47_041;

public fun is_set(): bool { KEEPER_X != 0 }

public fun point(): (u256, u256) {
    assert!(is_set(), E_NO_KEEPER_KEY);
    (KEEPER_X, KEEPER_Y)
}

/// TEST-ONLY point: 4_040_404 · Base8, the scalar of `circuits/v4/loan_action/gen-inputs.mjs` `KEEPER_TEST_SK`.
#[test_only]
public fun test_point(): (u256, u256) {
    (
        9728318635508080775911133748903445331525492048964637752651522223096826913760,
        3752127765140911425236106922548851490067373863838375353652266223789292136379,
    )
}

#[test_only]
public fun code_no_keeper_key(): u64 { E_NO_KEEPER_KEY }
