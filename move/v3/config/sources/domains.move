/// ASCII tag as a big-endian integer (E-38). `DOM_ACTL` is not a constant.
module essey_v3_config::domains;

const R: u256 = 21888242871839275222246405745257275088548364400416034343698204186575808495617;

// design decision Nov 10. The fee circuit enforces this cap. The basis-point divisor stays 10000.
const MAX_FEE_BPS: u64 = 1000;

const DOM_LOCK: u256 = 1871440200660123870059; // ess3/lock
const DOM_LNULL: u256 = 479088691368991695137900; // ess3/lnull
const DOM_RESID: u256 = 479088691369017313814884; // ess3/resid
const DOM_RBLIND: u256 = 122646704990468419334270564; // ess3/rblind
const DOM_BID: u256 = 7310313283827951972; // ess3/bid
const DOM_BOUNDS: u256 = 122646704990450883134121075; // ess3/bounds
const DOM_SELLER: u256 = 122646704990469531730994546; // ess3/seller
const DOM_SBLIND: u256 = 122646704990469518845898340; // ess3/sblind
const DOM_ITEM: u256 = 1871440200660073866605; // ess3/item
const DOM_ISALT: u256 = 479088691368978892811380; // ess3/isalt
const DOM_INULL: u256 = 479088691368978810236012; // ess3/inull
const DOM_DUMMY: u256 = 479088691368957452316025; // ess3/dummy
const DOM_FEE: u256 = 7310313283828213093; // ess3/fee
const DOM_FBLIND: u256 = 122646704990455225194737252; // ess3/fblind
const DOM_ACT: u256 = 7310313283827884916; // ess3/act
const DOM_ROUND: u256 = 479088691369017481719396; // ess3/round
const DOM_OFFER: u256 = 479088691369004444837234; // ess3/offer
const DOM_REQ: u256 = 7310313283828999537; // ess3/req
const DOM_TSALT: u256 = 479088691369026137451636; // ess3/tsalt
const DOM_LBLIND: u256 = 122646704990461822264503908; // ess3/lblind
const DOM_LOCK_COLL: u256 = 8037774458254909633214026837100; // ess3/lockcoll
const DOM_A1: u256 = 28555911264952625; // ess3/a1
const DOM_A2: u256 = 28555911264952626; // ess3/a2
const DOM_A2O: u256 = 7310313283827872367; // ess3/a2o
const DOM_A2D: u256 = 7310313283827872356; // ess3/a2d
const DOM_A3: u256 = 28555911264952627; // ess3/a3
const DOM_A6: u256 = 28555911264952630; // ess3/a6
const DOM_A6O: u256 = 7310313283827873391; // ess3/a6o
const DOM_A6D: u256 = 7310313283827873380; // ess3/a6d
const DOM_A6P: u256 = 7310313283827873392; // ess3/a6p
const DOM_JS: u256 = 28555911264954995; // ess3/js
const DOM_JSO: u256 = 7310313283828478831; // ess3/jso
const DOM_DEP: u256 = 7310313283828082032; // ess3/dep
const DOM_BLIND: u256 = 479088691368948711124580; // ess3/blind
const DOM_HEALTH: u256 = 122646704990457436918543464; // ess3/health
const DOM_PRICE: u256 = 479088691369008941327205; // ess3/price
const DOM_CL: u256 = 8037774458254261124767736095595; // ess3/colllock
const DOM_KPR: u256 = 7310313283828543602; // ess3/kpr
const DOM_SALEKEY: u256 = 31397556477560195724971042169; // ess3/salekey
const DOM_CNULL: u256 = 479088691368953040432236; // ess3/cnull

public fun r(): u256 { R }

public fun max_fee_bps(): u64 { MAX_FEE_BPS }

public fun field_of(id: ID): u256 {
    id.to_address().to_u256() % R
}

/// Nov 10: a raw address is never a field element, because A and A + R alias under `mod R`.
/// Same digest-to-field reading as the pool `ext_hash`.
public fun addr_field(a: address): u256 {
    sui::address::from_bytes(sui::hash::keccak256(&sui::bcs::to_bytes(&a))).to_u256() % R
}

public fun dom_lock(): u256 { DOM_LOCK }
public fun dom_lnull(): u256 { DOM_LNULL }
public fun dom_resid(): u256 { DOM_RESID }
public fun dom_rblind(): u256 { DOM_RBLIND }
public fun dom_bid(): u256 { DOM_BID }
public fun dom_bounds(): u256 { DOM_BOUNDS }
public fun dom_seller(): u256 { DOM_SELLER }
public fun dom_sblind(): u256 { DOM_SBLIND }
public fun dom_item(): u256 { DOM_ITEM }
public fun dom_isalt(): u256 { DOM_ISALT }
public fun dom_inull(): u256 { DOM_INULL }
public fun dom_dummy(): u256 { DOM_DUMMY }
public fun dom_fee(): u256 { DOM_FEE }
public fun dom_fblind(): u256 { DOM_FBLIND }
public fun dom_act(): u256 { DOM_ACT }
public fun dom_round(): u256 { DOM_ROUND }
public fun dom_offer(): u256 { DOM_OFFER }
public fun dom_req(): u256 { DOM_REQ }
public fun dom_tsalt(): u256 { DOM_TSALT }
public fun dom_lblind(): u256 { DOM_LBLIND }
public fun dom_lock_coll(): u256 { DOM_LOCK_COLL }
public fun dom_a1(): u256 { DOM_A1 }
public fun dom_a2(): u256 { DOM_A2 }
public fun dom_a2o(): u256 { DOM_A2O }
public fun dom_a2d(): u256 { DOM_A2D }
public fun dom_a3(): u256 { DOM_A3 }
public fun dom_a6(): u256 { DOM_A6 }
public fun dom_a6o(): u256 { DOM_A6O }
public fun dom_a6d(): u256 { DOM_A6D }
public fun dom_a6p(): u256 { DOM_A6P }
public fun dom_js(): u256 { DOM_JS }
public fun dom_jso(): u256 { DOM_JSO }
public fun dom_dep(): u256 { DOM_DEP }
public fun dom_blind(): u256 { DOM_BLIND }
public fun dom_health(): u256 { DOM_HEALTH }
public fun dom_price(): u256 { DOM_PRICE }
public fun dom_cl(): u256 { DOM_CL }
public fun dom_kpr(): u256 { DOM_KPR }
public fun dom_salekey(): u256 { DOM_SALEKEY }
public fun dom_cnull(): u256 { DOM_CNULL }
