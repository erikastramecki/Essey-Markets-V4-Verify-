#!/usr/bin/env python3
"""One edit per case for check-step-complete-membership-tests.sh.
usage: mutate.py <case> <membership-package-dir> <MembershipKey.lean> <MembershipMint.lean> <MembershipIssuer.lean>
`mutate.py list` prints "<case> <pass|fail|norun> <text the gate must print>" per line (norun: the gate must exit 2). An edit whose anchor is not found
exactly once raises."""
import re, sys

A = "public fun bump_epoch(_: &PassAdminCap, key: &mut PassKey) {\n"
USE = "use sui::poseidon::poseidon_bn254;\n"
M = "essey_v4_membership::membership"
ZERO = " {\n    key.epoch = 0;\n}\n\n"
RESHARE = "    key.epoch = 0;\n    transfer::share_object(key);\n}\n\n"
FRESH = "PassKey { id: object::new(ctx), ax: 0, ay: 0, version: 0, epoch: 0, role: 0, code_version: 1 }"
SIG = "key: &PassKey, tag: u256, proof: vector<u8>, room: ID, nonce: u256, clock: &Clock, ctx: &TxContext"
FP = "from_proof(key, tag, proof, room, option::none(), nonce, 1, clock, ctx)"
ALL = "{ tag, room: _, n0: _, nonce: _, domain: _, role: _, seal: _ }"

def sub(s, a, b):
    assert s.count(a) == 1, (a, s.count(a))
    return s.replace(a, b)

def before(text):
    return lambda s: sub(s, A, text + A)

def use(line, text):
    return lambda s: sub(sub(s, USE, USE + line), A, text + A)

def swap(a, b):
    return lambda s: sub(s, a, b)

def resub(pattern, repl):
    def run(s):
        out, n = re.subn(pattern, repl, s)
        assert n == 1, (pattern, n)
        return out
    return run

MOVE, KEY, MINT, ISSUER = "move", "key", "mint", "issuer"
NO_STEP, NO_CAP = "-wipe", "has no PassAdminCap parameter"
CASES = {
    "real-tree": ("pass", None, None, "3 functions and constructors match, 488 VK bytes match"),
    "real-tree-cap": ("pass", None, None, "1 cap function and CapStep constructor match"),
    "cap-reader-allowed": ("pass", MOVE, before("public fun cap_id(cap: &PassAdminCap): ID { object::id(cap) }\n\n"), ""),
    "cap-step-added": ("fail", MOVE, before("public fun drop_issuer(cap: &mut PassAdminCap, issuer: IssuerKey) {\n    let _: u8 = df::remove(&mut cap.id, issuer);\n}\n\n"), "-drop_issuer"),
    "cap-step-by-value": ("fail", MOVE, before("public fun keep_cap(cap: PassAdminCap, to: address) {\n    transfer::transfer(cap, to);\n}\n\n"), "-keep_cap"),
    "capstep-constructor-removed": ("fail", ISSUER, resub(r"\n  \| rotate \(cap : Mutation PassAdminCap\)[^\n]*\n[^\n]*\n[^\n]*\n", "\n  | none : CapStep default default default default\n"), "-rotate"),
    "capstep-constructor-extra": ("fail", ISSUER, resub(r"(\n      CapStep cap.val world \(rotate cap key ax ay world\).1.val \(rotate cap key ax ay world\).2.2\n)", r"\1  | wipe (c : PassAdminCap) (w : World) : CapStep c w c w\n"), "+wipe"),
    "comment-ignored": ("pass", MOVE, before("// public fun wipe(key: &mut PassKey) {}\n/* public fun zop(\n    key: &mut PassKey) {} */\n"), ""),
    "test-only-ignored": ("pass", MOVE, before("#[test_only]\npublic fun wipe(key: &mut PassKey)" + ZERO), ""),
    "reader-allowed": ("pass", MOVE, before("public fun epoch(key: &PassKey): u64 { key.epoch }\n\n"), ""),
    "step-added": ("fail", MOVE, before("public fun wipe(_: &PassAdminCap, key: &mut PassKey)" + ZERO), NO_STEP),
    "step-without-cap": ("fail", MOVE, before("public(package) fun wipe(\n    key: &mut PassKey,\n    v: u64,\n) {\n    key.version = v;\n}\n\n"), "wipe can change a PassKey and " + NO_CAP),
    "entry-caught": ("fail", MOVE, before("entry fun wipe(_: &PassAdminCap, key: &mut PassKey)" + ZERO), NO_STEP),
    "bump-loses-cap": ("fail", MOVE, swap(A, "public fun bump_epoch(key: &mut PassKey) {\n"), "bump_epoch can change a PassKey and " + NO_CAP),
    "private-writer-refused": ("fail", MOVE, before("fun wipe(key: &mut PassKey)" + ZERO), "wipe writes a PassKey field"),
    "constructor-removed": ("fail", KEY, resub(r"\n  \| bump_epoch \(cap : PassAdminCap\)[^\n]*\n[^\n]*\n", "\n"), "-bump_epoch"),
    "constructor-extra": ("fail", KEY, resub(r"(\n      Step key.val \(bump_epoch cap key\).val\n)", r"\1  | wipe (key : Mutation PassKey) : Step key.val key.val\n"), "+wipe"),
    "mut-ref-returned": ("fail", MOVE, before("public fun epoch_mut(_: &PassAdminCap, key: &mut PassKey): &mut u64 { &mut key.epoch }\n\n"), "epoch_mut returns a mutable reference"),
    "third-pass-constructor": ("fail", MOVE, swap("#[test_only]\npublic fun mint_for_testing", "public fun mint_for_testing"), "Membership is packed in: from_proof, from_proof_seal, mint_for_testing"),
    "membership-gains-drop": ("fail", MOVE, swap("public struct Membership {", "public struct Membership has drop {"), "struct Membership has abilities ['Drop']"),
    "cap-loses-store": ("fail", MOVE, swap("public struct PassAdminCap has key, store {", "public struct PassAdminCap has key {"), "struct PassAdminCap has abilities ['Key']"),
    "key-built-without-cap": ("fail", MOVE, before("public fun open_key(ctx: &mut TxContext) {\n    transfer::share_object(" + FRESH + ");\n}\n\n"), "open_key builds a PassKey and " + NO_CAP),
    "second-cap": ("fail", MOVE, before("public fun second_cap(ctx: &mut TxContext) {\n    transfer::transfer(PassAdminCap { id: object::new(ctx) }, ctx.sender());\n}\n\n"), "PassAdminCap is packed in: init, second_cap"),
    "vk-byte-differs-in-lean": ("fail", MINT, swap("(199 : BoundedNat (2^8)), (226 :", "(199 : BoundedNat (2^8)), (227 :"), "VK in MembershipMint.lean (488 bytes) differs"),
    "vk-byte-differs-in-move": ("fail", MOVE, swap('const VK: vector<u8> = x"c7e2', 'const VK: vector<u8> = x"c7e3'), "VK in MembershipMint.lean (488 bytes) differs"),
    "vk-swapped-for-another-constant": ("fail", MOVE, swap("    let vk = VK;\n", "    let vk = SEAL_LIST;\n"), "the constant assert_proved loads is not printed as hex bytes"),
    "key-unpacked": ("fail", MOVE, before("public fun retire(_: &PassAdminCap, key: PassKey) {\n    let PassKey { id, ax: _, ay: _, version: _, epoch: _, role: _, code_version: _ } = key;\n    id.delete();\n}\n\n"), "PassKey is unpacked in: retire"),
    "pass-laundered": ("fail", MOVE, before("public fun launder(mut m: Membership): Membership {\n    m.role = 0;\n    m\n}\n\n"), "a field of Membership is borrowed mutably in: launder"),
    "pass-written-by-reference": ("fail", MOVE, before("public fun demote(m: &mut Membership) {\n    m.role = 0;\n}\n\n"), "demote takes a Membership other than by value"),
    "seventh-consume": ("fail", MOVE, before("public fun consume_any(m: Membership): u256 {\n    let Membership " + ALL + " = m;\n    tag\n}\n\n"), "Membership is unpacked in: consume, consume_any"),
    "pass-held-in-a-struct": ("fail", MOVE, before("public struct Held { m: Membership }\npublic fun prove_held(" + SIG + "): Held { Held { m: " + FP + " } }\npublic fun peek(h: &Held): (u256, ID) { (h.m.tag, h.m.room) }\npublic fun release(h: Held): (u256, ID) { let Held { m } = h; consume(m) }\n\n"), "membership::Held has a field whose type mentions Membership"),
    "pass-field-read-elsewhere": ("fail", MOVE, before("public fun peek_tag(m: Membership): u256 {\n    let t = m.tag;\n    let Membership { tag: _, room: _, n0: _, nonce: _, domain: _, role: _, seal: _ } = m;\n    t\n}\n\n"), "peek_tag borrows a field of Membership"),
    "verified-without-a-pass": ("fail", MOVE, before("public fun verified_tag(key: &PassKey, tag: u256, proof: vector<u8>, room: ID, nonce: u256, clock: &Clock): u256 {\n    assert_proved(key, tag, context_of(1, room, vector[]), nonce, &proof, clock);\n    tag\n}\n\n"), "assert_proved is called from: from_proof, from_proof_seal, verified_tag"),
    "build-fails": ("norun", MOVE, before("public fun broken(): u64 { true }\n\n"), "the membership package did not build"),
    "r1-qualified": ("fail", MOVE, before("public fun wipe(_: &PassAdminCap, key: &mut " + M + "::PassKey)" + ZERO), NO_STEP),
    "r1-alias": ("fail", MOVE, use("use " + M + "::PassKey as Pk;\n", "public fun wipe(_: &PassAdminCap, key: &mut Pk)" + ZERO), NO_STEP),
    "mod-alias": ("fail", MOVE, use("use " + M + " as mb;\n", "public fun wipe(_: &PassAdminCap, key: &mut mb::PassKey)" + ZERO), NO_STEP),
    "spaced-path": ("fail", MOVE, before("public fun wipe(_: &PassAdminCap, key: &mut essey_v4_membership :: membership :: PassKey)" + ZERO), NO_STEP),
    "newline-path": ("fail", MOVE, before("public fun wipe(_: &PassAdminCap, key: &mut " + M + "::\n    PassKey)" + ZERO), NO_STEP),
    "global-path": ("fail", MOVE, before("public fun wipe(_: &PassAdminCap, key: &mut ::" + M + "::PassKey)" + ZERO), NO_STEP),
    "paren-type": ("fail", MOVE, before("public fun wipe(_: &PassAdminCap, key: &mut (PassKey))" + ZERO), NO_STEP),
    "by-value-reshare": ("fail", MOVE, before("public fun wipe(_: &PassAdminCap, mut key: PassKey) {\n" + RESHARE), NO_STEP),
    "ext-test-only": ("fail", MOVE, before("#[ext(test_only)]\npublic fun wipe(_: &PassAdminCap, key: &mut PassKey)" + ZERO), NO_STEP),
    "string-slashes": ("fail", MOVE, before("const SL: vector<u8> = b\"//\"; public fun wipe(_: &PassAdminCap, key: &mut PassKey) {\n    let _ = SL;\n    key.epoch = 0;\n}\n\n"), NO_STEP),
    "cap-alias-returned": ("fail", MOVE, use("use " + M + "::PassAdminCap as Cap;\n", "public fun pass_cap(c: Cap): Cap { c }\n\n"), "pass_cap returns PassAdminCap"),
    "vec-wrapper": ("fail", MOVE, before("public fun wipe(_: &PassAdminCap, mut keys: vector<PassKey>) {\n    let mut key = keys.pop_back();\n    keys.destroy_empty();\n" + RESHARE), NO_STEP),
}

if sys.argv[1] == "list":
    for name, (want, _, _, text) in CASES.items():
        print("%s %s %s" % (name, want, text))
    sys.exit(0)
case, move, key, mint, issuer = sys.argv[1:6]
want, target, edit, _ = CASES[case]
if target is not None:
    path = {MOVE: move + "/sources/membership.move", KEY: key, MINT: mint, ISSUER: issuer}[target]
    text = open(path).read()
    open(path, "w").write(edit(text))
