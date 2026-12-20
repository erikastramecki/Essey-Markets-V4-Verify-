import essey_v4_seal_specs.Key_ids
import Proofs.Bytes

/-! D4 for the two key ids the loan package builds (`seal_policy.move:38-43`, `outer.move:38-42`) and D5, the slot
of `hCtx` (`digests.move:85-100`). Each id is blake2b256 of a fixed prefix and fixed-width fields, so the bytes
determine the arguments. -/
namespace Proofs.KeyIds

open essey_v4_seal_specs.Key_ids
open Proofs.Bytes

/-- `b"ess4/req"`. -/
def reqPrefix : List (BoundedNat (2^8)) := [101, 115, 115, 52, 47, 114, 101, 113]

/-- `b"ess4/kpr"`. -/
def kprPrefix : List (BoundedNat (2^8)) := [101, 115, 115, 52, 47, 107, 112, 114]

theorem request_pre_eq (leaf : BoundedNat (2^256)) (market : _root_.Object.ID) :
    request_pre leaf market = reqPrefix ++ (bcsUIntBe 32 market.bytes.bytes.val ++ bcsUIntLe 32 leaf.val) :=
  List.append_assoc _ _ _

theorem keeper_pre_eq (leaf : BoundedNat (2^256)) : keeper_pre leaf = kprPrefix ++ bcsUIntLe 32 leaf.val := rfl

/-- `request_key_id` hashes exactly `request_pre` and leaves the world as it was. -/
theorem request_key_id_eq (leaf : BoundedNat (2^256)) (market : _root_.Object.ID) (world : World) :
    _root_.essey_v4.Seal_policy.request_key_id leaf market world
      = ((_root_.Hash.blake2b256 (request_pre leaf market) world).1, world) := rfl

/-- `keeper_key_id` hashes exactly `keeper_pre` and leaves the world as it was. -/
theorem keeper_key_id_eq (leaf : BoundedNat (2^256)) (world : World) :
    _root_.essey_v4.Outer.keeper_key_id leaf world = ((_root_.Hash.blake2b256 (keeper_pre leaf) world).1, world) :=
  rfl

theorem request_pre_length (leaf : BoundedNat (2^256)) (market : _root_.Object.ID) :
    (request_pre leaf market).length = 72 := by
  rw [request_pre_eq, List.length_append, List.length_append, be_length, le_length]
  rfl

theorem keeper_pre_length (leaf : BoundedNat (2^256)) : (keeper_pre leaf).length = 40 := by
  rw [keeper_pre_eq, List.length_append, le_length]
  rfl

theorem request_pre_inj (leaf leaf2 : BoundedNat (2^256)) (market market2 : _root_.Object.ID)
    (h : request_pre leaf market = request_pre leaf2 market2) : leaf = leaf2 ∧ market = market2 := by
  rw [request_pre_eq, request_pre_eq] at h
  have h2 := List.append_cancel_left h
  have h3 := List.append_inj h2 (by rw [be_length, be_length])
  exact ⟨u256_bytes_inj _ _ h3.2, id_bytes_inj _ _ h3.1⟩

theorem keeper_pre_inj (leaf leaf2 : BoundedNat (2^256)) (h : keeper_pre leaf = keeper_pre leaf2) : leaf = leaf2 := by
  rw [keeper_pre_eq, keeper_pre_eq] at h
  exact u256_bytes_inj _ _ (List.append_cancel_left h)

/-- The two preimages differ in length, 72 against 40. -/
theorem request_ne_keeper (leaf leaf2 : BoundedNat (2^256)) (market : _root_.Object.ID) :
    request_pre leaf market ≠ keeper_pre leaf2 := by
  intro h
  have hl := congrArg List.length h
  rw [request_pre_length, keeper_pre_length] at hl
  exact absurd hl (by decide)

/-- The spec's copy of `DOM_V4CTX2` is the package's. -/
theorem ctx2_tag_eq :
    _root_.essey_v4.Domains.dom_v4ctx2 = large_uint_u256_122646705062530213699942450 := by
  apply BoundedNat.ext
  show _root_.essey_v4.Domains.large_uint_u256_122646705062530213699942450.val = _
  rw [_root_.essey_v4.Domains.large_uint_u256_122646705062530213699942450_val,
    large_uint_u256_122646705062530213699942450_val]

/-- `digests::ctx2` is Poseidon over `ctx2_input`. -/
theorem ctx2_eq (h_dir_ab h_dir_ba : BoundedNat (2^256)) (now_s grid_start_s : BoundedNat (2^64))
    (ext slot keeper_x keeper_y h1 fault_root : BoundedNat (2^256)) :
    _root_.essey_v4.Digests.ctx2 h_dir_ab h_dir_ba now_s grid_start_s ext slot keeper_x keeper_y h1 fault_root
      = _root_.Poseidon.poseidon_bn254
          (ctx2_input h_dir_ab h_dir_ba now_s grid_start_s ext slot keeper_x keeper_y h1 fault_root) := by
  unfold _root_.essey_v4.Digests.ctx2 ctx2_input
  rw [ctx2_tag_eq]
  rfl

/-- `slot` is element 6 of the `hCtx` input. -/
theorem ctx2_input_slot (h_dir_ab h_dir_ba : BoundedNat (2^256)) (now_s grid_start_s : BoundedNat (2^64))
    (ext slot keeper_x keeper_y h1 fault_root : BoundedNat (2^256)) :
    (ctx2_input h_dir_ab h_dir_ba now_s grid_start_s ext slot keeper_x keeper_y h1 fault_root).getD 6 default
      = slot := rfl

/-- `DOM_V4KREAD`, the keeper read's slot (`domains.move:13`, `seal_policy.move:249`), is not 0. -/
theorem kread_ne_zero : _root_.essey_v4.Domains.dom_v4kread ≠ (0 : BoundedNat (2^256)) := by
  intro h
  have hv := congrArg BoundedNat.val h
  have hk : _root_.essey_v4.Domains.dom_v4kread.val = 479088691650462442938724 :=
    _root_.essey_v4.Domains.large_uint_u256_479088691650462442938724_val
  rw [hk] at hv
  exact absurd hv (by decide)

/-- D5: an `hCtx` input built with the keeper read's slot differs from one built with slot 0. -/
theorem read_ne_action (h_dir_ab h_dir_ba : BoundedNat (2^256)) (now_s grid_start_s : BoundedNat (2^64))
    (ext keeper_x keeper_y h1 fault_root : BoundedNat (2^256))
    (h_dir_ab2 h_dir_ba2 : BoundedNat (2^256)) (now_s2 grid_start_s2 : BoundedNat (2^64))
    (ext2 keeper_x2 keeper_y2 h12 fault_root2 : BoundedNat (2^256)) :
    ctx2_input h_dir_ab h_dir_ba now_s grid_start_s ext _root_.essey_v4.Domains.dom_v4kread keeper_x keeper_y h1
        fault_root
      ≠ ctx2_input h_dir_ab2 h_dir_ba2 now_s2 grid_start_s2 ext2 (0 : BoundedNat (2^256)) keeper_x2 keeper_y2 h12
        fault_root2 := by
  intro h
  have h6 := congrArg (fun l => l.getD 6 default) h
  simp only [ctx2_input_slot] at h6
  exact kread_ne_zero h6

end Proofs.KeyIds
