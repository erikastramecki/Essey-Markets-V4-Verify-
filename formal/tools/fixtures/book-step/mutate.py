#!/usr/bin/env python3
"""One edit per case for check-book-step-complete-tests.sh. usage: mutate.py <case> <move-root> <lean> <frame> <proofs>
`mutate.py list` prints "<case> <pass|fail|nobuild>" per line. An edit whose anchor is not found exactly once raises."""
import os, re, sys

A = "public fun roll(book: &mut StateBook) {\n"
USE = "use sui::event;\n"
WIPE = " {\n    let _: bool = df::remove(&mut book.id, NullKey { nullifier: n });\n}\n\n"
RESHARE = "    let _: bool = df::remove(&mut book.id, NullKey { nullifier: n });\n    transfer::share_object(book);\n}\n\n"
PACK = "StateBook { id: object::new(ctx), tree: state_tree::new(), tree_no: 0, retired: false }"
OUTER = "public fun inner_digest(c1: &vector<u256>): u256 {\n"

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

BOOK, LEAN, FRAME, OUT, ACT, MANY = "book", "lean", "frame", "outer", "action", "many"
PASS_ROOM = "public fun pass_room(st_null: u256): ID {"
INIT = "    transfer::share_object(" + PACK + ");\n"
WIPE_FN = "public fun wipe(book: &mut StateBook, n: u256)" + WIPE
CTOR = "  | outside (b : StateBook)"
WIPE_SPEC = "\n#[mode(spec), ext(spec(prove, ignore_abort))]\nfun wipe_keeps_spent(book: &mut StateBook, n: u256) {\n    state_book::wipe(book, n);\n    ensures(true);\n}\n"

def many(book=None, lean=None, frame=None, proof=None):
    return {BOOK: book, LEAN: lean, FRAME: frame, "proof": proof}

def wrapper(s):
    s = sub(s, "public struct StateBook has key {", "public struct Wrap has key { id: UID, b: StateBook }\n\npublic struct StateBook has key, store {")
    s = sub(s, INIT, "    transfer::share_object(Wrap { id: object::new(ctx), b: " + PACK + " });\n")
    return sub(s, A, "public fun wipe(w: &mut Wrap, n: u256) {\n    let _: bool = df::remove(&mut w.b.id, NullKey { nullifier: n });\n}\n\n" + A)
CASES = {
    "real-tree": ("pass", None, None),
    "unspend-added": ("fail", BOOK, before("public fun unspend(_cap: &BookAdminCap, book: &mut StateBook, n: u256)" + WIPE)),
    "constructor-removed": ("fail", LEAN, resub(r"\n  \| roll \(book : Mutation StateBook\) \(world : World\) \(h : roll.aborts book world = .NoAbort\) :\n.*\n", "\n")),
    "spec-removed": ("fail", FRAME, resub(r"\bfun roll_keeps_spent\b", "fun roll_frame")),
    "spec-commented-out": ("fail", FRAME, resub(r"\nfun roll_keeps_spent\b", "\n// fun roll_keeps_spent")),
    "proof-file-removed": ("fail", "proofs", "roll_keeps_spent_correct.lean"),
    "outside-removed": ("fail", LEAN, resub(r"\n  \| outside \(b : StateBook\).*\n", "\n")),
    "outside-twice": ("fail", LEAN, resub(r"\n  \| outside \(b : StateBook\)", "\n  | outside (q : Nat) : Step a a\n  | outside (b : StateBook)")),
    "duplicate-constructor": ("fail", LEAN, resub(r"\n  \| roll \(book : Mutation", "\n  | roll (q : Nat) : Step a a\n  | roll (book : Mutation")),
    "test-only-ignored": ("pass", BOOK, before("#[test_only]\npublic fun zap(book: &mut StateBook) { roll(book) }\n\n")),
    "comment-ignored": ("pass", BOOK, before("// public fun zap(book: &mut StateBook) {}\n/* public fun zop(\n    book: &mut StateBook) {} */\n")),
    "private-ignored": ("pass", BOOK, before("fun zap(book: &mut StateBook) { roll(book) }\n\n")),
    "multi-line-caught": ("fail", BOOK, before("public fun zap(\n    _cap: &BookAdminCap,\n    book: &mut\n        StateBook,\n    x: u64,\n) {\n    let _ = x;\n    let _ = book;\n}\n\n")),
    "package-caught": ("fail", BOOK, before("public(package) fun zap(book: &mut StateBook) { let _ = book; }\n\n")),
    "entry-caught": ("fail", BOOK, before("entry fun zap(book: &mut StateBook) { let _ = book; }\n\n")),
    "uid-mut-refused": ("fail", BOOK, before("public(package) fun uid_mut(book: &mut StateBook): &mut UID { &mut book.id }\n\n")),
    "uid-ref-refused": ("fail", BOOK, before("public fun uid(book: &StateBook): &UID { &book.id }\n\n")),
    "null-key-refused": ("fail", BOOK, before("public fun key(n: u256): NullKey { NullKey { nullifier: n } }\n\n")),
    "leaf-key-refused": ("fail", BOOK, before("public(package) fun leaf_key(\n    leaf: u256,\n): LeafKey { LeafKey { leaf } }\n\n")),
    "second-pack-refused": ("fail", BOOK, before("public fun twin(ctx: &mut TxContext) {\n    transfer::share_object(" + PACK + ");\n}\n\n")),
    "private-second-pack-refused": ("fail", BOOK, before("fun twin(ctx: &mut TxContext) {\n    transfer::share_object(" + PACK + ");\n}\n\n")),
    "unpack-refused": ("fail", BOOK, before("fun burn(book: StateBook, heir: &mut StateBook) {\n    let StateBook { id, tree, tree_no: _, retired: _ } = book;\n    df::add(&mut heir.id, 7u8, tree);\n    id.delete();\n}\n\n")),
    "r1-qualified": ("fail", BOOK, before("public fun wipe(book: &mut essey_v4::state_book::StateBook, n: u256)" + WIPE)),
    "r1-alias": ("fail", BOOK, both(lambda s: sub(s, USE, USE + "use essey_v4::state_book::StateBook as Bk;\n"), before("public fun wipe(book: &mut Bk, n: u256)" + WIPE))),
    "mod-alias": ("fail", BOOK, both(lambda s: sub(s, USE, USE + "use essey_v4::state_book as sb;\n"), before("public fun wipe(book: &mut sb::StateBook, n: u256)" + WIPE))),
    "spaced-path": ("fail", BOOK, before("public fun wipe(book: &mut essey_v4 :: state_book :: StateBook, n: u256)" + WIPE)),
    "newline-path": ("fail", BOOK, before("public fun wipe(book: &mut essey_v4::state_book::\n    StateBook, n: u256)" + WIPE)),
    "global-path": ("fail", BOOK, before("public fun wipe(book: &mut ::essey_v4::state_book::StateBook, n: u256)" + WIPE)),
    "paren-type": ("fail", BOOK, before("public fun wipe(book: &mut (StateBook), n: u256)" + WIPE)),
    "by-value-reshare": ("fail", BOOK, before("public fun wipe(mut book: StateBook, n: u256) {\n" + RESHARE)),
    "ext-test-only": ("fail", BOOK, before("#[ext(test_only)]\npublic fun wipe(book: &mut StateBook, n: u256)" + WIPE)),
    "string-slashes": ("fail", BOOK, before("const SL: vector<u8> = b\"//\"; public fun wipe(book: &mut StateBook, n: u256) {\n    let _ = SL;\n    let _: bool = df::remove(&mut book.id, NullKey { nullifier: n });\n}\n\n")),
    "key-alias": ("fail", BOOK, both(lambda s: sub(s, USE, USE + "use essey_v4::state_book::NullKey as NK;\n"), before("public fun key(n: u256): NK { NullKey { nullifier: n } }\n\n"))),
    "vec-wrapper": ("fail", BOOK, before("public fun wipe(mut books: vector<StateBook>, n: u256) {\n    let mut book = books.pop_back();\n    books.destroy_empty();\n" + RESHARE)),
    "elsewhere-by-value": ("fail", OUT, lambda s: sub(s, OUTER, "public fun hold(book: StateBook): StateBook { book }\n\n" + OUTER)),
    "elsewhere-names-key": ("fail", OUT, lambda s: sub(s, OUTER, "fun spy(k: essey_v4::state_book::NullKey): u64 { let _ = k; 0 }\n\n" + OUTER)),
    "elsewhere-uid-mut": ("fail", OUT, lambda s: sub(s, OUTER, "public struct Box has key { id: sui::object::UID }\n\npublic fun uid_mut(b: &mut Box): &mut sui::object::UID { &mut b.id }\n\n" + OUTER)),
    "elsewhere-mut-ref-allowed": ("pass", OUT, lambda s: sub(s, OUTER, "public fun poke(book: &mut StateBook) { book.roll() }\n\n" + OUTER)),
    # W4: the book's two writes are reached only through the proven entries and prove_fault.
    "new-mark-faulted-caller": ("fail", OUT, lambda s: sub(s, OUTER, "public fun poke(book: &mut StateBook, leaf: u256) { book.mark_faulted(leaf) }\n\n" + OUTER)),
    "private-mark-faulted-caller": ("fail", OUT, lambda s: sub(s, OUTER, "fun poke(book: &mut StateBook, leaf: u256) { book.mark_faulted(leaf) }\n\n" + OUTER)),
    "new-fault-inner-caller": ("fail", OUT, lambda s: sub(s, OUTER, "public fun poke(book: &mut StateBook, leaf: u256) { fault_inner(book, leaf, 0, option::none()) }\n\n" + OUTER)),
    "new-apply-caller": ("fail", ACT, lambda s: sub(s, PASS_ROOM, "public fun sneak(book: &mut StateBook) {\n    let _ = book.apply(0, 0, 0, vector[], 0, outer::parse_for(0, vector[]), 0);\n}\n\n" + PASS_ROOM)),
    "private-apply-caller": ("fail", ACT, lambda s: sub(s, PASS_ROOM, "fun sneak(book: &mut StateBook) {\n    let _ = book.apply(0, 0, 0, vector[], 0, outer::parse_for(0, vector[]), 0);\n}\n\n" + PASS_ROOM)),
    "apply-made-public": ("fail", BOOK, lambda s: sub(s, "public(package) fun apply(\n", "public fun apply(\n")),
    # Review r3.
    "init-loop-two-books": ("fail", BOOK, lambda s: sub(s, INIT, "    let mut i = 0;\n    while (i < 2) {\n    " + INIT + "        i = i + 1;\n    };\n")),
    # The compiler refuses it (ESC02006, "Module initializers cannot be called directly"), so there is nothing to gate.
    "twin-calls-init": ("nobuild", BOOK, before("public fun twin(ctx: &mut TxContext) { init(ctx) }\n\n")),
    "plant-foreign-nullkey": ("fail", BOOK, before("public fun plant(id: &mut UID, n: u256) { df::add(id, NullKey { nullifier: n }, true) }\n\n")),
    "private-plant-refused": ("fail", BOOK, before("fun plant(id: &mut UID, n: u256) { df::add(id, NullKey { nullifier: n }, true) }\n\n")),
    "false-ctor-weak-spec": ("fail", MANY, many(
        before(WIPE_FN), lambda s: sub(s, CTOR, "  | wipe (b : StateBook) (w : World) (hf : False) : Step (b, w) (b, w)\n" + CTOR),
        lambda s: s + WIPE_SPEC, ("wipe_keeps_spent_correct.lean", "-- placeholder\n"))),
    "commented-ctor-orphan-proof": ("fail", MANY, many(
        before(WIPE_FN), lambda s: sub(s, CTOR, "  /- parked\n  | wipe (b : StateBook) (w : World) : Step (b, w) (b, w)\n  -/\n" + CTOR),
        lambda s: s + "\n// parked: fun wipe_keeps_spent(book: &mut StateBook, n: u256) {}\n", ("wipe_keeps_spent_correct.lean", "-- parked\n"))),
    "wrapper-in-init": ("fail", BOOK, wrapper),
    "step-returns-mut-tree": ("fail", BOOK, lambda s: sub(s,
        "public fun set_retired(_cap: &BookAdminCap, book: &mut StateBook, retired: bool) { book.retired = retired }",
        "public fun set_retired(_cap: &BookAdminCap, book: &mut StateBook, retired: bool): &mut Tree { book.retired = retired; &mut book.tree }")),
    # Passes by reasoning, not by a check: the one StateBook ever packed is shared in init, so no caller holds one
    # by value to hand to a generic function.
    "generic-hold-allowed": ("pass", BOOK, before("public fun hold<T: key>(x: T): T { x }\n\n")),
    # Outside this gate's threat model: source, constructor, spec and proof file edited together, with a constructor
    # nobody can build and a spec that says nothing. Left to review.
    "deception-left-to-review": ("pass", MANY, many(
        before(WIPE_FN), lambda s: sub(s, CTOR, "  | wipe (b : StateBook) (w : World) (hf : False) : Step (b, w) (b, w)\n" + CTOR),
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

paths = {BOOK: move + "/v4/loan/sources/state_book.move", OUT: move + "/v4/loan/sources/outer.move",
         ACT: move + "/v4/loan/sources/action.move", LEAN: lean, FRAME: frame}
if target == "proofs":
    os.remove(os.path.join(proofs, edit))
elif target == MANY:
    for key in (BOOK, LEAN, FRAME):
        if edit[key]:
            rewrite(paths[key], edit[key])
    open(os.path.join(proofs, edit["proof"][0]), "w").write(edit["proof"][1])
elif target is not None:
    rewrite(paths[target], edit)
