pragma circom 2.1.6;

// ASCII tag as a big-endian integer, the same values as essey_v3_config::domains (E-38).

function R() {
    return 21888242871839275222246405745257275088548364400416034343698204186575808495617;
}

// ess3/lock
function DOM_LOCK() {
    return 1871440200660123870059;
}

// ess3/lnull
function DOM_LNULL() {
    return 479088691368991695137900;
}

// ess3/resid
function DOM_RESID() {
    return 479088691369017313814884;
}

// ess3/rblind
function DOM_RBLIND() {
    return 122646704990468419334270564;
}

// ess3/bid
function DOM_BID() {
    return 7310313283827951972;
}

// ess3/bounds
function DOM_BOUNDS() {
    return 122646704990450883134121075;
}

// ess3/seller
function DOM_SELLER() {
    return 122646704990469531730994546;
}

// ess3/sblind
function DOM_SBLIND() {
    return 122646704990469518845898340;
}

// ess3/item
function DOM_ITEM() {
    return 1871440200660073866605;
}

// ess3/isalt
function DOM_ISALT() {
    return 479088691368978892811380;
}

// ess3/inull
function DOM_INULL() {
    return 479088691368978810236012;
}

// ess3/dummy
function DOM_DUMMY() {
    return 479088691368957452316025;
}

// ess3/fee
function DOM_FEE() {
    return 7310313283828213093;
}

// ess3/fblind
function DOM_FBLIND() {
    return 122646704990455225194737252;
}

// ess3/act
function DOM_ACT() {
    return 7310313283827884916;
}

// ess3/round
function DOM_ROUND() {
    return 479088691369017481719396;
}

// ess3/offer
function DOM_OFFER() {
    return 479088691369004444837234;
}

// ess3/req
function DOM_REQ() {
    return 7310313283828999537;
}

// ess3/tsalt
function DOM_TSALT() {
    return 479088691369026137451636;
}

// ess3/lblind
function DOM_LBLIND() {
    return 122646704990461822264503908;
}

// ess3/lockcoll
function DOM_LOCK_COLL() {
    return 8037774458254909633214026837100;
}

// ess3/a1
function DOM_A1() {
    return 28555911264952625;
}

// ess3/a2
function DOM_A2() {
    return 28555911264952626;
}

// ess3/a2o
function DOM_A2O() {
    return 7310313283827872367;
}

// ess3/a2d
function DOM_A2D() {
    return 7310313283827872356;
}

// ess3/a3
function DOM_A3() {
    return 28555911264952627;
}

// ess3/a6
function DOM_A6() {
    return 28555911264952630;
}

// ess3/a6o
function DOM_A6O() {
    return 7310313283827873391;
}

// ess3/a6d
function DOM_A6D() {
    return 7310313283827873380;
}

// ess3/a6p
function DOM_A6P() {
    return 7310313283827873392;
}

// ess3/js
function DOM_JS() {
    return 28555911264954995;
}

// ess3/jso
function DOM_JSO() {
    return 7310313283828478831;
}

// ess3/dep
function DOM_DEP() {
    return 7310313283828082032;
}

// ess3/blind
function DOM_BLIND() {
    return 479088691368948711124580;
}

// ess3/health
function DOM_HEALTH() {
    return 122646704990457436918543464;
}

// ess3/price
function DOM_PRICE() {
    return 479088691369008941327205;
}

// ess3/colllock
function DOM_CL() {
    return 8037774458254261124767736095595;
}

// ess3/kpr
function DOM_KPR() {
    return 7310313283828543602;
}

// ess3/salekey
function DOM_SALEKEY() {
    return 31397556477560195724971042169;
}

// ess3/cnull
function DOM_CNULL() {
    return 479088691368953040432236;
}

// design decision Nov 10. The fee circuit enforces this cap. The basis-point
// divisor stays 10000. Same value as essey_v3_config::domains and domains.ts.
function MAX_FEE_BPS() {
    return 1000;
}
