-- sui-lean:proof-source v1
import essey_v4_digest_specs.Builders

-- sui-lean:obligation-fingerprint v1 name=venue_correct sha256=c92fb466eb7f779f963bc56e6a003b207493bb5e952b9682cdc66e234eb89c03
namespace essey_v4_digest_specs.Builders_Proofs

open essey_v4_digest_specs.Builders

theorem venue_tag : essey_v4.Domains.dom_venue = large_uint_u256_479088691650509470070117 := by
  apply BoundedNat.ext
  rw [essey_v4.Domains.dom_venue, essey_v4.Domains.large_uint_u256_479088691650509470070117_val, large_uint_u256_479088691650509470070117_val]

/-- The hash input of `digests::venue`, element by element. -/
theorem venue_input_eq (market pool_l pool_c : Object.ID) :
    venue_input market pool_l pool_c =
      [essey_v4.Domains.dom_venue, essey_v3_config.Domains.field_of market,
        essey_v3_config.Domains.field_of pool_l, essey_v3_config.Domains.field_of pool_c] := by
  rw [venue_tag]
  rfl

theorem venue_correct (market : _root_.Object.ID) (pool_l : _root_.Object.ID) (pool_c : _root_.Object.ID) : essey_v4_digest_specs.Builders.venue_correct market pool_l pool_c := by
  unfold essey_v4_digest_specs.Builders.venue_correct
  intro _
  have hdig : essey_v4.Digests.venue market pool_l pool_c =
      Poseidon.poseidon_bn254 (venue_input market pool_l pool_c) := by
    rw [venue_input_eq]
    rfl
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold venue_spec.ensures
  simp only [hdig, venue_input_eq, Bool.and_eq_true]
  exact ⟨⟨(bn_eq_iff _ _).mpr rfl, rfl⟩, (bn_eq_iff _ _).mpr rfl⟩

end essey_v4_digest_specs.Builders_Proofs
export essey_v4_digest_specs.Builders_Proofs (venue_correct)
