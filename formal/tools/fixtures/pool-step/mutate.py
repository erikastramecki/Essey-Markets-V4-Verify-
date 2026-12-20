#!/usr/bin/env python3
"""One edit per case for check-step-complete-tests.sh. usage: mutate.py <case> <move-root> <lean> <frame> <proofs>
`mutate.py list` prints "<case> <pass|fail|nobuild>" per line. An edit whose anchor is not found exactly once raises."""
import os, re, sys

A = "public fun roll_tree<T>(p: &mut Pool<T>) {\n"
USE = "use sui::event;\n"
WIPE = " {\n    let _: bool = table::remove(&mut p.nullifiers, n);\n}\n\n"
RESHARE = "    let _: bool = table::remove(&mut p.nullifiers, n);\n    transfer::share_object(p);\n}\n\n"
FIELDS = (" {\n        id: object::new(ctx),\n        version: VERSION,\n        tree: merkle_tree::new(DEPTH),\n"
          "        nullifiers: table::new(ctx),\n        balance: balance::zero(),\n        faucet: balance::zero(),\n"
          "        reserved_pairs: 0,\n        room_reserved: table::new(ctx),\n        allowed_rooms: vec_set::empty(),\n"
          "        mode: MODE_LIVE,\n        fee_cfg: object::id(cfg),\n        relayer_fee,\n"
          "        pvk_js: option::none<PreparedVerifyingKey>(),\n        pvk_dep: option::none<PreparedVerifyingKey>(),\n"
          "        vk_js_version: 0,\n        vk_dep_version: 0,\n        vk_js_hash: vector[],\n        vk_dep_hash: vector[],\n"
          "        stub: false,\n    }")
STRUCT = "public struct Pool<phantom T> has key {"
SHARE = "    transfer::share_object(pool);\n"
SET_MODE = ("public fun set_mode<T>(_cap: &PoolAdminCap, p: &mut Pool<T>, mode: u8) {\n    check_version(p);\n"
            "    assert!(mode <= MODE_CLOSED, E_MODE);\n    p.mode = mode\n}")
OUTER = ("module essey_v4_pool::outer;\n\nuse essey_v4_pool::pool::{Self, Pool};\nuse sui::table::Table;\n\n"
         "public struct Box has key { id: UID, t: Table<u256, bool> }\n\n")

def before(text):
    return lambda s: sub(s, A, text + A)

def sub(s, a, b):
    assert s.count(a) == 1, (a, s.count(a))
    return s.replace(a, b)

def both(*edits):
    def run(s):
        for e in edits:
            s = e(s)
        return s
    return run

def resub(pattern, repl):
    def run(s):
        out, n = re.subn(pattern, repl, s)
        assert n == 1, (pattern, n)
        return out
    return run

POOL, LEAN, FRAME, OUT, MANY = "pool", "lean", "frame", "outer", "many"
CTOR = "  | roll_tree (p : Mutation (Pool t)) (world : World)\n"
WIPE_FN = "public fun wipe<T>(p: &mut Pool<T>, n: u256)" + WIPE
WIPE_SPEC = ("\n#[mode(spec), ext(spec(prove, ignore_abort))]\nfun wipe_keeps_spent<T>(p: &mut Pool<T>, n: u256) {\n"
             "    pool::wipe(p, n);\n    ensures(true);\n}\n")

def many(pool=None, lean=None, frame=None, proof=None):
    return {POOL: pool, LEAN: lean, FRAME: frame, "proof": proof}

def wrapper(s):
    s = sub(s, STRUCT, "public struct Wrap<phantom T> has key { id: UID, p: Pool<T> }\n\n"
            "public struct Pool<phantom T> has key, store {")
    s = sub(s, SHARE, "    transfer::share_object(Wrap { id: object::new(ctx), p: pool });\n")
    return sub(s, A, "public fun wipe<T>(w: &mut Wrap<T>, n: u256) {\n"
               "    let _: bool = table::remove(&mut w.p.nullifiers, n);\n}\n\n" + A)

UNPACK = ("fun burn<T>(p: Pool<T>, heir: &mut Pool<T>) {\n    let Pool { id, version: _, tree, nullifiers, balance, faucet, "
          "reserved_pairs: _, room_reserved, allowed_rooms: _, mode: _, fee_cfg: _, relayer_fee: _, pvk_js: _, pvk_dep: _, "
          "vk_js_version: _, vk_dep_version: _, vk_js_hash: _, vk_dep_hash: _, stub: _ } = p;\n"
          "    dynamic_field::add(&mut heir.id, 7u8, tree);\n    dynamic_field::add(&mut heir.id, 8u8, nullifiers);\n"
          "    dynamic_field::add(&mut heir.id, 9u8, room_reserved);\n    heir.balance.join(balance);\n"
          "    heir.faucet.join(faucet);\n    id.delete();\n}\n\n")
TWIN = "fun twin<T>(cfg: &FeeConfig<T>, relayer_fee: u64, ctx: &mut TxContext) {\n    let pool = Pool<T>" + FIELDS + \
    ";\n    transfer::share_object(pool);\n}\n\n"

CASES = {
    "real-tree": ("pass", None, None),
    "unspend-added": ("fail", POOL, before("public fun unspend<T>(_cap: &PoolAdminCap, p: &mut Pool<T>, n: u256)" + WIPE)),
    "constructor-removed": ("fail", LEAN, resub(r"\n  \| roll_tree \(p : Mutation \(Pool t\)\) \(world : World\)\n.*\n.*\n", "\n")),
    "spec-removed": ("fail", FRAME, resub(r"\bfun roll_tree_keeps_spent\b", "fun roll_tree_frame")),
    "spec-commented-out": ("fail", FRAME, resub(r"\nfun roll_tree_keeps_spent\b", "\n// fun roll_tree_keeps_spent")),
    "proof-file-removed": ("fail", "proofs", "roll_tree_keeps_spent_correct.lean"),
    "duplicate-constructor": ("fail", LEAN, resub(r"\n  \| roll_tree ", "\n  | roll_tree (q : Nat) : Step a w a w\n  | roll_tree ")),
    "test-only-ignored": ("pass", POOL, before("#[test_only]\npublic fun zap<T>(p: &mut Pool<T>) { roll_tree(p) }\n\n")),
    "test-only-two-attrs-ignored": ("pass", POOL, before("#[test_only]\n#[allow(unused)]\npublic fun zap<T>(p: &mut Pool<T>) { roll_tree(p) }\n\n")),
    "comment-ignored": ("pass", POOL, before("// public fun zap<T>(p: &mut Pool<T>) {}\n/* public fun zop<T>(\n    p: &mut Pool<T>) {} */\n")),
    "private-ignored": ("pass", POOL, before("fun zap<T>(p: &mut Pool<T>) { roll_tree(p) }\n\n")),
    "multi-line-caught": ("fail", POOL, before("public fun zap<T, W: drop>(\n    _cap: &PoolAdminCap,\n    p: &mut Pool<\n        T,\n    >,\n    x: u64,\n) {\n    let _ = x;\n    let _ = p;\n}\n\n")),
    "package-caught": ("fail", POOL, before("public(package) fun zap<T>(p: &mut Pool<T>) { let _ = p; }\n\n")),
    "entry-caught": ("fail", POOL, before("entry fun zap<T>(p: &mut Pool<T>) { let _ = p; }\n\n")),
    "uid-escape-refused": ("fail", POOL, before("public fun uid_mut<T>(p: &mut Pool<T>): &mut UID { &mut p.id }\n\n")),
    "uid-ref-refused": ("fail", POOL, before("public fun uid<T>(p: &Pool<T>): &UID { &p.id }\n\n")),
    "field-escape-refused": ("fail", POOL, before("public fun nul_mut<T>(\n    p: &mut Pool<T>,\n): &mut Table<u256, bool> { &mut p.nullifiers }\n\n")),
    "plant-uid-refused": ("fail", POOL, before("public fun plant(id: &mut UID, n: u256) { dynamic_field::add(id, n, true) }\n\n")),
    "abilities-store-refused": ("fail", POOL, lambda s: sub(s, STRUCT, "public struct Pool<phantom T> has key, store {")),
    "second-pack-refused": ("fail", POOL, before("public " + TWIN)),
    "private-second-pack-refused": ("fail", POOL, before(TWIN)),
    "unpack-refused": ("fail", POOL, before(UNPACK)),
    "elsewhere-by-value": ("fail", OUT, OUTER + "public fun hold<T>(p: Pool<T>): Pool<T> { p }\n"),
    "elsewhere-uid-mut": ("fail", OUT, OUTER + "public fun uid_mut(b: &mut Box): &mut UID { &mut b.id }\n"),
    "elsewhere-table-mut": ("fail", OUT, OUTER + "public fun t_mut(b: &mut Box): &mut Table<u256, bool> { &mut b.t }\n"),
    "elsewhere-mut-ref-allowed": ("pass", OUT, OUTER + "public fun poke<T>(p: &mut Pool<T>) { pool::roll_tree(p) }\n"),
    # Review REV-LEANLOAN2-r1 gate2: twelve spellings that hid a function from the source-regex gate, adapted to Pool.
    "r1-qualified": ("fail", POOL, before("public fun wipe<T>(p: &mut essey_v4_pool::pool::Pool<T>, n: u256)" + WIPE)),
    "r1-alias": ("fail", POOL, both(lambda s: sub(s, USE, USE + "use essey_v4_pool::pool::Pool as Pl;\n"),
                                    before("public fun wipe<T>(p: &mut Pl<T>, n: u256)" + WIPE))),
    "mod-alias": ("fail", POOL, both(lambda s: sub(s, USE, USE + "use essey_v4_pool::pool as pl;\n"),
                                     before("public fun wipe<T>(p: &mut pl::Pool<T>, n: u256)" + WIPE))),
    "spaced-path": ("fail", POOL, before("public fun wipe<T>(p: &mut essey_v4_pool :: pool :: Pool<T>, n: u256)" + WIPE)),
    "newline-path": ("fail", POOL, before("public fun wipe<T>(p: &mut essey_v4_pool::pool::\n    Pool<T>, n: u256)" + WIPE)),
    "global-path": ("fail", POOL, before("public fun wipe<T>(p: &mut ::essey_v4_pool::pool::Pool<T>, n: u256)" + WIPE)),
    "paren-type": ("fail", POOL, before("public fun wipe<T>(p: &mut (Pool<T>), n: u256)" + WIPE)),
    "by-value-reshare": ("fail", POOL, before("public fun wipe<T>(mut p: Pool<T>, n: u256) {\n" + RESHARE)),
    "ext-test-only": ("fail", POOL, before("#[ext(test_only)]\npublic fun wipe<T>(p: &mut Pool<T>, n: u256)" + WIPE)),
    "string-slashes": ("fail", POOL, before("const SL: vector<u8> = b\"//\"; public fun wipe<T>(p: &mut Pool<T>, n: u256) {\n"
                                            "    let _ = SL;\n    let _: bool = table::remove(&mut p.nullifiers, n);\n}\n\n")),
    # The loan book keeps nullifiers under a NullKey; the pool keeps them in a Table, so the alias is on Table.
    "key-alias": ("fail", POOL, both(lambda s: sub(s, USE, USE + "use sui::table::Table as Tb;\n"),
                                     before("public fun nul_mut<T>(p: &mut Pool<T>): &mut Tb<u256, bool> { &mut p.nullifiers }\n\n"))),
    "vec-wrapper": ("fail", POOL, before("public fun wipe<T>(mut ps: vector<Pool<T>>, n: u256) {\n    let mut p = ps.pop_back();\n"
                                         "    ps.destroy_empty();\n" + RESHARE)),
    # Review REV-LEANLOAN2-r1 r3: compiled-view evasions, adapted to Pool.
    # The compiler refuses it (module initializers cannot be called directly), so there is nothing to gate.
    "twin-calls-init": ("nobuild", POOL, before("public fun twin(ctx: &mut TxContext) { init(ctx) }\n\n")),
    "false-ctor-weak-spec": ("fail", MANY, many(
        before(WIPE_FN), lambda s: sub(s, CTOR, "  | wipe (a : Pool t) (w : World) (hf : False) : Step a w a w\n" + CTOR),
        lambda s: s + WIPE_SPEC, ("wipe_keeps_spent_correct.lean", "-- placeholder\n"))),
    "commented-ctor-orphan-proof": ("fail", MANY, many(
        before(WIPE_FN), lambda s: sub(s, CTOR, "  /- parked\n  | wipe (a : Pool t) (w : World) : Step a w a w\n  -/\n" + CTOR),
        lambda s: s + "\n// parked: fun wipe_keeps_spent<T>(p: &mut Pool<T>, n: u256) {}\n",
        ("wipe_keeps_spent_correct.lean", "-- parked\n"))),
    "wrapper-in-create": ("fail", POOL, wrapper),
    "plain-wrapper-field": ("fail", POOL, before("public struct Hold<phantom T> { p: Pool<T> }\n\n")),
    "step-returns-mut-tree": ("fail", POOL, lambda s: sub(s, SET_MODE,
        "public fun set_mode<T>(_cap: &PoolAdminCap, p: &mut Pool<T>, mode: u8): &mut Tree {\n    check_version(p);\n"
        "    assert!(mode <= MODE_CLOSED, E_MODE);\n    p.mode = mode;\n    &mut p.tree\n}")),
    # Passes by reasoning, not by a check: every Pool is shared in create, so no caller holds one by value to hand to a
    # generic function, and a generic function cannot read or write a Pool field.
    "generic-hold-allowed": ("pass", POOL, before("public fun hold<X: key>(x: X): X { x }\n\n")),
    # Outside this gate's threat model: source, constructor, spec and proof file edited together, with a constructor
    # nobody can build and a spec that says nothing. Left to review.
    "deception-left-to-review": ("pass", MANY, many(
        before(WIPE_FN), lambda s: sub(s, CTOR, "  | wipe (a : Pool t) (w : World) (hf : False) : Step a w a w\n" + CTOR),
        lambda s: s + WIPE_SPEC, ("wipe_keeps_spent_correct.lean", "theorem wipe_keeps_spent_correct : True := trivial\n"))),
}

if sys.argv[1] == "list":
    for name, (want, _, _) in CASES.items():
        print(name, want)
    sys.exit(0)
case, move, lean, frame, proofs = sys.argv[1:6]
want, target, edit = CASES[case]

def rewrite(path, f):
    text = f(open(path).read())
    open(path, "w").write(text)

paths = {POOL: move + "/v4/pool/sources/pool.move", LEAN: lean, FRAME: frame}
if target == "proofs":
    os.remove(os.path.join(proofs, edit))
elif target == OUT:
    out = move + "/v4/pool/sources/outer.move"
    assert not os.path.exists(out), out
    open(out, "w").write(edit)
elif target == MANY:
    for key in (POOL, LEAN, FRAME):
        if edit[key]:
            rewrite(paths[key], edit[key])
    open(os.path.join(proofs, edit["proof"][0]), "w").write(edit["proof"][1])
elif target is not None:
    rewrite(paths[target], edit)
