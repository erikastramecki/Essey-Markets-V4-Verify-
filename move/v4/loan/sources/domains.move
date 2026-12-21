/// V4 tags: the ASCII text as a big-endian integer, the values of `circuits/v4/lib/domains_v4.circom`.
module essey_v4::domains;

const DOM_V4L: u256 = 7310313288124216428; // ess4/v4l
const DOM_V4C: u256 = 7310313288124216419; // ess4/v4c
const DOM_V4D: u256 = 7310313288124216420; // ess4/v4d
const DOM_V4K: u256 = 7310313288124216427; // ess4/v4k
const DOM_V4CTX: u256 = 479088691650508647265400; // ess4/v4ctx
const DOM_V4CTX2: u256 = 122646705062530213699942450; // ess4/v4ctx2
const DOM_V4DIR: u256 = 479088691650508647328114; // ess4/v4dir
const DOM_V4PX: u256 = 1871440201759799406712; // ess4/v4px
const DOM_STCFG: u256 = 479088691650496836101735; // ess4/stcfg
const DOM_V4KREAD: u256 = 479088691650462442938724; // ess4/kread
const DOM_V4KRNULL: u256 = 122646705062518385544621164; // ess4/krnull
const DOM_V4FAULT: u256 = 479088691650440683940980; // ess4/fault
const DOM_VENUE: u256 = 479088691650509470070117; // ess4/venue
const DOM_V4IMT: u256 = 7310313288123379060; // ess4/imt
/// V4-6 agent limits are ON HOLD: the cap sub-circuit's digest takes this slot of `hCtx` when it is built.
const AGENT_LIMITS_DIGEST_ON_HOLD: u256 = 0;

public fun dom_v4l(): u256 { DOM_V4L }

public fun dom_v4c(): u256 { DOM_V4C }

public fun dom_v4d(): u256 { DOM_V4D }

public fun dom_v4k(): u256 { DOM_V4K }

public fun dom_v4ctx(): u256 { DOM_V4CTX }

public fun dom_v4ctx2(): u256 { DOM_V4CTX2 }

public fun dom_v4dir(): u256 { DOM_V4DIR }

public fun dom_v4px(): u256 { DOM_V4PX }

public fun dom_stcfg(): u256 { DOM_STCFG }

public fun dom_v4kread(): u256 { DOM_V4KREAD }

/// KEEPER_READ's nullifier tag. The Seal policy (D-M7) must not look it up in the spent set: it never spends.
public fun dom_v4krnull(): u256 { DOM_V4KRNULL }

public fun dom_v4fault(): u256 { DOM_V4FAULT }

public fun dom_venue(): u256 { DOM_VENUE }

public fun dom_v4imt(): u256 { DOM_V4IMT }

public fun agent_limits_digest(): u256 { AGENT_LIMITS_DIGEST_ON_HOLD }
