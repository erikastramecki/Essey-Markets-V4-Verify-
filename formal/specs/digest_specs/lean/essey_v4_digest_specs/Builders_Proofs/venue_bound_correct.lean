-- sui-lean:proof-source v1
import essey_v4_digest_specs.Builders

-- sui-lean:obligation-fingerprint v1 name=venue_bound_correct sha256=dccf14502aaaa654211f923857186f036d9b4275f7974f0435caed7640307d60
namespace essey_v4_digest_specs.Builders_Proofs

open essey_v4_digest_specs.Builders

/-- The 256-bit number an object id is. -/
def idNat (id : Object.ID) : Nat := (Address.to_u256 (Object.id_to_address id)).val

theorem r_val : essey_v3_config.Domains.r.val = 21888242871839275222246405745257275088548364400416034343698204186575808495617 := by
  rw [essey_v3_config.Domains.r, essey_v3_config.Domains.large_uint_u256_21888242871839275222246405745257275088548364400416034343698204186575808495617_val]

/-- `field_of` keeps an id's remainder mod `r` and nothing else. -/
theorem field_of_val (id : Object.ID) :
    (essey_v3_config.Domains.field_of id).val = idNat id % essey_v3_config.Domains.r.val := rfl

/-- Observation 4: two ids give the same `venue` field exactly when they are congruent mod `r`. -/
theorem field_of_eq_iff (a b : Object.ID) :
    essey_v3_config.Domains.field_of a = essey_v3_config.Domains.field_of b ↔
      idNat a % essey_v3_config.Domains.r.val = idNat b % essey_v3_config.Domains.r.val := by
  rw [← field_of_val, ← field_of_val]
  exact (bn_val_inj _ _).symm

theorem idNat_inj (a b : Object.ID) (h : idNat a = idNat b) : a = b := by
  cases a with | mk a => cases a with | mk a =>
  cases b with | mk b => cases b with | mk b =>
  have hab : a = b := BoundedNat.ext h
  rw [hab]

/-- `field_of` is injective on ids below `r`. -/
theorem field_of_inj_below_r (a b : Object.ID) (ha : idNat a < essey_v3_config.Domains.r.val)
    (hb : idNat b < essey_v3_config.Domains.r.val)
    (h : essey_v3_config.Domains.field_of a = essey_v3_config.Domains.field_of b) : a = b := by
  have hm := (field_of_eq_iff a b).mp h
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hm
  exact idNat_inj a b hm

/-- The ids `venue` folds on testnet: markets `sui/tusdsui`, `tusdsui/sui` and pools `sui`, `tusdsui`
(`deployments/essey-v4.testnet.json:53`, `:54`, `:36`, `:37`). The two pool ids are above `r`. -/
def deployedIds : List Nat := [
    0x1c6f9616226904dc16a62f4b8edbfd4c0229623051947e4213703580187ca1ad,
    0x24f03286aa319bc12131edc89cda89ac68227d33c0a058fb2e5364b9f09d299f,
    0x9fa2e29f7867f7dead1660a54aa487baa469e48daf504a9dd13ecfadaa06b647,
    0x637f96b4e41c6242df7e7b793033558db113a3dfcc67ebfb311608ecd8c8cca3]

theorem deployedIds_incongruent :
    ∀ x ∈ deployedIds, ∀ y ∈ deployedIds, x % 21888242871839275222246405745257275088548364400416034343698204186575808495617 = y % 21888242871839275222246405745257275088548364400416034343698204186575808495617 → x = y := by
  decide

/-- D3 for `venue` on the deployed ids: among them `field_of` is injective. -/
theorem field_of_inj_deployed (a b : Object.ID) (ha : idNat a ∈ deployedIds) (hb : idNat b ∈ deployedIds)
    (h : essey_v3_config.Domains.field_of a = essey_v3_config.Domains.field_of b) : a = b := by
  have hm := (field_of_eq_iff a b).mp h
  rw [r_val] at hm
  exact idNat_inj a b (deployedIds_incongruent _ ha _ hb hm)

/-- D3 for `venue`: the hash input determines the three `field_of` values. -/
theorem venue_input_inj (market pool_l pool_c market2 pool_l2 pool_c2 : Object.ID)
    (h : venue_input market pool_l pool_c = venue_input market2 pool_l2 pool_c2) :
    essey_v3_config.Domains.field_of market = essey_v3_config.Domains.field_of market2 ∧
      essey_v3_config.Domains.field_of pool_l = essey_v3_config.Domains.field_of pool_l2 ∧
      essey_v3_config.Domains.field_of pool_c = essey_v3_config.Domains.field_of pool_c2 := by
  have h' : [large_uint_u256_479088691650509470070117, essey_v3_config.Domains.field_of market,
      essey_v3_config.Domains.field_of pool_l, essey_v3_config.Domains.field_of pool_c] =
      [large_uint_u256_479088691650509470070117, essey_v3_config.Domains.field_of market2,
        essey_v3_config.Domains.field_of pool_l2, essey_v3_config.Domains.field_of pool_c2] := h
  simp only [List.cons.injEq, and_true, true_and] at h'
  exact h'

theorem venue_bound_correct (market : _root_.Object.ID) (pool_l : _root_.Object.ID) (pool_c : _root_.Object.ID) (market2 : _root_.Object.ID) (pool_l2 : _root_.Object.ID) (pool_c2 : _root_.Object.ID) : essey_v4_digest_specs.Builders.venue_bound_correct market pool_l pool_c market2 pool_l2 pool_c2 := by
  unfold essey_v4_digest_specs.Builders.venue_bound_correct venue_bound_spec.requires
  intro hreq
  obtain ⟨h1, h2, h3⟩ := venue_input_inj _ _ _ _ _ _ (eq_of_beq (hreq ▸ rfl))
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold venue_bound_spec.ensures
  simp [BoundedNat.eq, h1, h2, h3]

end essey_v4_digest_specs.Builders_Proofs
export essey_v4_digest_specs.Builders_Proofs (venue_bound_correct)
