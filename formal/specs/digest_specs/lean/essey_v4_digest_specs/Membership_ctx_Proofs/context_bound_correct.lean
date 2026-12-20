-- sui-lean:proof-source v1
import essey_v4_digest_specs.Membership_ctx

-- sui-lean:obligation-fingerprint v1 name=context_bound_correct sha256=c8477684c33ee8ea72893bcba51107c0783bdbcb6a61285a4578e9f8d3c804ca
namespace essey_v4_digest_specs.Membership_ctx_Proofs

open essey_v4_digest_specs.Membership_ctx

/-- D3 for the membership context: the hash input determines the domain and the four halves. -/
theorem context_input_inj (domain room_lo room_hi bind_lo bind_hi : BoundedNat (2^256))
    (domain2 room_lo2 room_hi2 bind_lo2 bind_hi2 : BoundedNat (2^256))
    (h : context_input domain room_lo room_hi bind_lo bind_hi =
      context_input domain2 room_lo2 room_hi2 bind_lo2 bind_hi2) :
    domain = domain2 ∧ room_lo = room_lo2 ∧ room_hi = room_hi2 ∧ bind_lo = bind_lo2 ∧ bind_hi = bind_hi2 := by
  have h' : [
      large_uint_u256_1871440201759651492984, domain, room_lo, room_hi, bind_lo, bind_hi] = [
      large_uint_u256_1871440201759651492984, domain2, room_lo2, room_hi2, bind_lo2, bind_hi2] := h
  simp only [List.cons.injEq, and_true, true_and] at h'
  obtain ⟨h1, h2, h3, h4, h5⟩ := h'
  exact ⟨h1, h2, h3, h4, h5⟩

theorem context_bound_correct (domain : BoundedNat (2^256)) (room_lo : BoundedNat (2^256)) (room_hi : BoundedNat (2^256)) (bind_lo : BoundedNat (2^256)) (bind_hi : BoundedNat (2^256)) (domain2 : BoundedNat (2^256)) (room_lo2 : BoundedNat (2^256)) (room_hi2 : BoundedNat (2^256)) (bind_lo2 : BoundedNat (2^256)) (bind_hi2 : BoundedNat (2^256)) : essey_v4_digest_specs.Membership_ctx.context_bound_correct domain room_lo room_hi bind_lo bind_hi domain2 room_lo2 room_hi2 bind_lo2 bind_hi2 := by
  unfold essey_v4_digest_specs.Membership_ctx.context_bound_correct context_bound_spec.requires
  intro hreq
  obtain ⟨h1, h2, h3, h4, h5⟩ := context_input_inj _ _ _ _ _ _ _ _ _ _ (eq_of_beq (hreq ▸ rfl))
  subst h1 h2 h3 h4 h5
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold context_bound_spec.ensures
  simp [BoundedNat.eq]

end essey_v4_digest_specs.Membership_ctx_Proofs
export essey_v4_digest_specs.Membership_ctx_Proofs (context_bound_correct)
