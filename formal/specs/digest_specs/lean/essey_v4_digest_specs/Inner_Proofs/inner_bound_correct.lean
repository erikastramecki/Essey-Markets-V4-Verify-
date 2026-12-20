-- sui-lean:proof-source v1
import essey_v4_digest_specs.Inner

-- sui-lean:obligation-fingerprint v1 name=inner_bound_correct sha256=9a4c8642f539fea6f00f0fa4d6ae4d7a4db8cbc56a18360ee87b0cee21366558
namespace essey_v4_digest_specs.Inner_Proofs

open essey_v4_digest_specs.Inner

/-- The three hash inputs of `inner_digest` read places 0 to 33 of the words; a missing place reads as the
default word. -/
theorem inner_a_places (c : List (BoundedNat (2^256))) : inner_a_input c = [
      large_uint_u256_7310313288124216427, c.getD 0 default, c.getD 1 default, c.getD 2 default, c.getD 3 default,
      c.getD 4 default, c.getD 5 default, c.getD 6 default, c.getD 7 default, c.getD 8 default, c.getD 9 default,
      c.getD 10 default, c.getD 11 default, c.getD 12 default, c.getD 13 default, c.getD 14 default] := rfl

theorem inner_b_places (h : BoundedNat (2^256)) (c : List (BoundedNat (2^256))) : inner_b_input h c = [
      h, c.getD 15 default, c.getD 16 default, c.getD 17 default, c.getD 18 default, c.getD 19 default, c.getD 20
      default, c.getD 21 default, c.getD 22 default, c.getD 23 default, c.getD 24 default, c.getD 25 default, c.getD
      26 default, c.getD 27 default, c.getD 28 default, c.getD 29 default] := rfl

theorem inner_c_places (h : BoundedNat (2^256)) (c : List (BoundedNat (2^256))) : inner_c_input h c = [
      h, c.getD 30 default, c.getD 31 default, c.getD 32 default, c.getD 33 default] := rfl

theorem inner_bound_correct (h_a : BoundedNat (2^256)) (h_b : BoundedNat (2^256)) (c1 : (List (BoundedNat (2^256)))) (h_a2 : BoundedNat (2^256)) (h_b2 : BoundedNat (2^256)) (c2 : (List (BoundedNat (2^256)))) : essey_v4_digest_specs.Inner.inner_bound_correct h_a h_b c1 h_a2 h_b2 c2 := by
  unfold essey_v4_digest_specs.Inner.inner_bound_correct
  intro hreq
  have hreq' : inner_bound_spec.requires h_a h_b c1 h_a2 h_b2 c2 := hreq ▸ rfl
  have hq := (inner_bound_spec.requires_conj h_a h_b c1 h_a2 h_b2 c2).mp hreq'
  simp only [Bool.and_eq_true, inner_bound_spec.requires.c1, inner_bound_spec.requires.c2,
    inner_bound_spec.requires.c3, beq_iff_eq] at hq
  obtain ⟨⟨hA, hB⟩, hC⟩ := hq
  rw [inner_a_places, inner_a_places] at hA
  rw [inner_b_places, inner_b_places] at hB
  rw [inner_c_places, inner_c_places] at hC
  simp only [List.cons.injEq, and_true, true_and] at hA hB hC
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ := hA
  obtain ⟨ga, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29⟩ := hB
  obtain ⟨gb, g30, g31, g32, g33⟩ := hC
  subst ga gb
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold inner_bound_spec.ensures
  have e0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have e1 : (1 : BoundedNat (2^64)).val = 1 := rfl
  have e2 : (2 : BoundedNat (2^64)).val = 2 := rfl
  have e3 : (3 : BoundedNat (2^64)).val = 3 := rfl
  have e4 : (4 : BoundedNat (2^64)).val = 4 := rfl
  have e5 : (5 : BoundedNat (2^64)).val = 5 := rfl
  have e6 : (6 : BoundedNat (2^64)).val = 6 := rfl
  have e7 : (7 : BoundedNat (2^64)).val = 7 := rfl
  have e8 : (8 : BoundedNat (2^64)).val = 8 := rfl
  have e9 : (9 : BoundedNat (2^64)).val = 9 := rfl
  have e10 : (10 : BoundedNat (2^64)).val = 10 := rfl
  have e11 : (11 : BoundedNat (2^64)).val = 11 := rfl
  have e12 : (12 : BoundedNat (2^64)).val = 12 := rfl
  have e13 : (13 : BoundedNat (2^64)).val = 13 := rfl
  have e14 : (14 : BoundedNat (2^64)).val = 14 := rfl
  have e15 : (15 : BoundedNat (2^64)).val = 15 := rfl
  have e16 : (16 : BoundedNat (2^64)).val = 16 := rfl
  have e17 : (17 : BoundedNat (2^64)).val = 17 := rfl
  have e18 : (18 : BoundedNat (2^64)).val = 18 := rfl
  have e19 : (19 : BoundedNat (2^64)).val = 19 := rfl
  have e20 : (20 : BoundedNat (2^64)).val = 20 := rfl
  have e21 : (21 : BoundedNat (2^64)).val = 21 := rfl
  have e22 : (22 : BoundedNat (2^64)).val = 22 := rfl
  have e23 : (23 : BoundedNat (2^64)).val = 23 := rfl
  have e24 : (24 : BoundedNat (2^64)).val = 24 := rfl
  have e25 : (25 : BoundedNat (2^64)).val = 25 := rfl
  have e26 : (26 : BoundedNat (2^64)).val = 26 := rfl
  have e27 : (27 : BoundedNat (2^64)).val = 27 := rfl
  have e28 : (28 : BoundedNat (2^64)).val = 28 := rfl
  have e29 : (29 : BoundedNat (2^64)).val = 29 := rfl
  have e30 : (30 : BoundedNat (2^64)).val = 30 := rfl
  have e31 : (31 : BoundedNat (2^64)).val = 31 := rfl
  have e32 : (32 : BoundedNat (2^64)).val = 32 := rfl
  have e33 : (33 : BoundedNat (2^64)).val = 33 := rfl
  simp only [MoveVector.borrow, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33,
    g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33]
  simp [BoundedNat.eq]

end essey_v4_digest_specs.Inner_Proofs
export essey_v4_digest_specs.Inner_Proofs (inner_bound_correct)
