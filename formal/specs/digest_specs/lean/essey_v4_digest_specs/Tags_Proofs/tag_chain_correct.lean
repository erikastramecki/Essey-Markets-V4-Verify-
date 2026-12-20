-- sui-lean:proof-source v1
import essey_v4_digest_specs.Tags

-- sui-lean:obligation-fingerprint v1 name=tag_chain_correct sha256=ed4195f7ca2903c91b80dd6154a8b3118a107c3eac18396a11e5986f33082163
namespace essey_v4_digest_specs.Tags_Proofs

/-- The 53 tag getters of `essey_v4::domains` and `essey_v3_config::domains`, smallest value first. -/
noncomputable def tagTable : List (BoundedNat (2^256)) := [
    essey_v3_config.Domains.dom_a1, essey_v3_config.Domains.dom_a2, essey_v3_config.Domains.dom_a3,
    essey_v3_config.Domains.dom_a6, essey_v3_config.Domains.dom_js, essey_v3_config.Domains.dom_a2d,
    essey_v3_config.Domains.dom_a2o, essey_v3_config.Domains.dom_a6d, essey_v3_config.Domains.dom_a6o,
    essey_v3_config.Domains.dom_a6p, essey_v3_config.Domains.dom_act, essey_v3_config.Domains.dom_bid,
    essey_v3_config.Domains.dom_dep, essey_v3_config.Domains.dom_fee, essey_v3_config.Domains.dom_jso,
    essey_v3_config.Domains.dom_kpr, essey_v3_config.Domains.dom_req, essey_v4.Domains.dom_v4c,
    essey_v4.Domains.dom_v4d, essey_v4.Domains.dom_v4k, essey_v4.Domains.dom_v4l, essey_v3_config.Domains.dom_item,
    essey_v3_config.Domains.dom_lock, essey_v4.Domains.dom_v4px, essey_v3_config.Domains.dom_blind,
    essey_v3_config.Domains.dom_cnull, essey_v3_config.Domains.dom_dummy, essey_v3_config.Domains.dom_inull,
    essey_v3_config.Domains.dom_isalt, essey_v3_config.Domains.dom_lnull, essey_v3_config.Domains.dom_offer,
    essey_v3_config.Domains.dom_price, essey_v3_config.Domains.dom_resid, essey_v3_config.Domains.dom_round,
    essey_v3_config.Domains.dom_tsalt, essey_v4.Domains.dom_v4fault, essey_v4.Domains.dom_v4kread,
    essey_v4.Domains.dom_stcfg, essey_v4.Domains.dom_v4ctx, essey_v4.Domains.dom_v4dir, essey_v4.Domains.dom_venue,
    essey_v3_config.Domains.dom_bounds, essey_v3_config.Domains.dom_fblind, essey_v3_config.Domains.dom_health,
    essey_v3_config.Domains.dom_lblind, essey_v3_config.Domains.dom_rblind, essey_v3_config.Domains.dom_sblind,
    essey_v3_config.Domains.dom_seller, essey_v4.Domains.dom_v4krnull, essey_v4.Domains.dom_v4ctx2,
    essey_v3_config.Domains.dom_salekey, essey_v3_config.Domains.dom_cl, essey_v3_config.Domains.dom_lock_coll]

theorem tagTable_vals : tagTable.map (·.val) = [
    28555911264952625, 28555911264952626, 28555911264952627, 28555911264952630, 28555911264954995,
    7310313283827872356, 7310313283827872367, 7310313283827873380, 7310313283827873391, 7310313283827873392,
    7310313283827884916, 7310313283827951972, 7310313283828082032, 7310313283828213093, 7310313283828478831,
    7310313283828543602, 7310313283828999537, 7310313288124216419, 7310313288124216420, 7310313288124216427,
    7310313288124216428, 1871440200660073866605, 1871440200660123870059, 1871440201759799406712,
    479088691368948711124580, 479088691368953040432236, 479088691368957452316025, 479088691368978810236012,
    479088691368978892811380, 479088691368991695137900, 479088691369004444837234, 479088691369008941327205,
    479088691369017313814884, 479088691369017481719396, 479088691369026137451636, 479088691650440683940980,
    479088691650462442938724, 479088691650496836101735, 479088691650508647265400, 479088691650508647328114,
    479088691650509470070117, 122646704990450883134121075, 122646704990455225194737252, 122646704990457436918543464,
    122646704990461822264503908, 122646704990468419334270564, 122646704990469518845898340,
    122646704990469531730994546, 122646705062518385544621164, 122646705062530213699942450,
    31397556477560195724971042169, 8037774458254261124767736095595, 8037774458254909633214026837100] := by
  simp only [tagTable, List.map,
    essey_v3_config.Domains.dom_a1, essey_v3_config.Domains.dom_a2, essey_v3_config.Domains.dom_a3,
    essey_v3_config.Domains.dom_a6, essey_v3_config.Domains.dom_js, essey_v3_config.Domains.dom_a2d,
    essey_v3_config.Domains.dom_a2o, essey_v3_config.Domains.dom_a6d, essey_v3_config.Domains.dom_a6o,
    essey_v3_config.Domains.dom_a6p, essey_v3_config.Domains.dom_act, essey_v3_config.Domains.dom_bid,
    essey_v3_config.Domains.dom_dep, essey_v3_config.Domains.dom_fee, essey_v3_config.Domains.dom_jso,
    essey_v3_config.Domains.dom_kpr, essey_v3_config.Domains.dom_req, essey_v4.Domains.dom_v4c,
    essey_v4.Domains.dom_v4d, essey_v4.Domains.dom_v4k, essey_v4.Domains.dom_v4l, essey_v3_config.Domains.dom_item,
    essey_v3_config.Domains.dom_lock, essey_v4.Domains.dom_v4px, essey_v3_config.Domains.dom_blind,
    essey_v3_config.Domains.dom_cnull, essey_v3_config.Domains.dom_dummy, essey_v3_config.Domains.dom_inull,
    essey_v3_config.Domains.dom_isalt, essey_v3_config.Domains.dom_lnull, essey_v3_config.Domains.dom_offer,
    essey_v3_config.Domains.dom_price, essey_v3_config.Domains.dom_resid, essey_v3_config.Domains.dom_round,
    essey_v3_config.Domains.dom_tsalt, essey_v4.Domains.dom_v4fault, essey_v4.Domains.dom_v4kread,
    essey_v4.Domains.dom_stcfg, essey_v4.Domains.dom_v4ctx, essey_v4.Domains.dom_v4dir, essey_v4.Domains.dom_venue,
    essey_v3_config.Domains.dom_bounds, essey_v3_config.Domains.dom_fblind, essey_v3_config.Domains.dom_health,
    essey_v3_config.Domains.dom_lblind, essey_v3_config.Domains.dom_rblind, essey_v3_config.Domains.dom_sblind,
    essey_v3_config.Domains.dom_seller, essey_v4.Domains.dom_v4krnull, essey_v4.Domains.dom_v4ctx2,
    essey_v3_config.Domains.dom_salekey, essey_v3_config.Domains.dom_cl, essey_v3_config.Domains.dom_lock_coll,
    essey_v3_config.Domains.large_uint_u256_28555911264952625_val,
    essey_v3_config.Domains.large_uint_u256_28555911264952626_val,
    essey_v3_config.Domains.large_uint_u256_28555911264952627_val,
    essey_v3_config.Domains.large_uint_u256_28555911264952630_val,
    essey_v3_config.Domains.large_uint_u256_28555911264954995_val,
    essey_v3_config.Domains.large_uint_u256_7310313283827872356_val,
    essey_v3_config.Domains.large_uint_u256_7310313283827872367_val,
    essey_v3_config.Domains.large_uint_u256_7310313283827873380_val,
    essey_v3_config.Domains.large_uint_u256_7310313283827873391_val,
    essey_v3_config.Domains.large_uint_u256_7310313283827873392_val,
    essey_v3_config.Domains.large_uint_u256_7310313283827884916_val,
    essey_v3_config.Domains.large_uint_u256_7310313283827951972_val,
    essey_v3_config.Domains.large_uint_u256_7310313283828082032_val,
    essey_v3_config.Domains.large_uint_u256_7310313283828213093_val,
    essey_v3_config.Domains.large_uint_u256_7310313283828478831_val,
    essey_v3_config.Domains.large_uint_u256_7310313283828543602_val,
    essey_v3_config.Domains.large_uint_u256_7310313283828999537_val,
    essey_v4.Domains.large_uint_u256_7310313288124216419_val,
    essey_v4.Domains.large_uint_u256_7310313288124216420_val,
    essey_v4.Domains.large_uint_u256_7310313288124216427_val,
    essey_v4.Domains.large_uint_u256_7310313288124216428_val,
    essey_v3_config.Domains.large_uint_u256_1871440200660073866605_val,
    essey_v3_config.Domains.large_uint_u256_1871440200660123870059_val,
    essey_v4.Domains.large_uint_u256_1871440201759799406712_val,
    essey_v3_config.Domains.large_uint_u256_479088691368948711124580_val,
    essey_v3_config.Domains.large_uint_u256_479088691368953040432236_val,
    essey_v3_config.Domains.large_uint_u256_479088691368957452316025_val,
    essey_v3_config.Domains.large_uint_u256_479088691368978810236012_val,
    essey_v3_config.Domains.large_uint_u256_479088691368978892811380_val,
    essey_v3_config.Domains.large_uint_u256_479088691368991695137900_val,
    essey_v3_config.Domains.large_uint_u256_479088691369004444837234_val,
    essey_v3_config.Domains.large_uint_u256_479088691369008941327205_val,
    essey_v3_config.Domains.large_uint_u256_479088691369017313814884_val,
    essey_v3_config.Domains.large_uint_u256_479088691369017481719396_val,
    essey_v3_config.Domains.large_uint_u256_479088691369026137451636_val,
    essey_v4.Domains.large_uint_u256_479088691650440683940980_val,
    essey_v4.Domains.large_uint_u256_479088691650462442938724_val,
    essey_v4.Domains.large_uint_u256_479088691650496836101735_val,
    essey_v4.Domains.large_uint_u256_479088691650508647265400_val,
    essey_v4.Domains.large_uint_u256_479088691650508647328114_val,
    essey_v4.Domains.large_uint_u256_479088691650509470070117_val,
    essey_v3_config.Domains.large_uint_u256_122646704990450883134121075_val,
    essey_v3_config.Domains.large_uint_u256_122646704990455225194737252_val,
    essey_v3_config.Domains.large_uint_u256_122646704990457436918543464_val,
    essey_v3_config.Domains.large_uint_u256_122646704990461822264503908_val,
    essey_v3_config.Domains.large_uint_u256_122646704990468419334270564_val,
    essey_v3_config.Domains.large_uint_u256_122646704990469518845898340_val,
    essey_v3_config.Domains.large_uint_u256_122646704990469531730994546_val,
    essey_v4.Domains.large_uint_u256_122646705062518385544621164_val,
    essey_v4.Domains.large_uint_u256_122646705062530213699942450_val,
    essey_v3_config.Domains.large_uint_u256_31397556477560195724971042169_val,
    essey_v3_config.Domains.large_uint_u256_8037774458254261124767736095595_val,
    essey_v3_config.Domains.large_uint_u256_8037774458254909633214026837100_val]

/-- D1: read left to right the table only goes up. -/
theorem tagTable_increasing : List.Pairwise (fun a b : BoundedNat (2^256) => a.val < b.val) tagTable := by
  have h : List.Pairwise (fun a b : Nat => a < b) (tagTable.map (·.val)) := by
    rw [tagTable_vals]
    decide
  exact List.pairwise_map.mp h

/-- D1: no two of the 53 tags are equal. -/
theorem tagTable_distinct : List.Pairwise (fun a b : BoundedNat (2^256) => a ≠ b) tagTable :=
  tagTable_increasing.imp fun {a b} (hlt : a.val < b.val) (heq : a = b) => by
    subst heq
    exact Nat.lt_irrefl _ hlt

/-- D1: every tag is below the field modulus `r`. -/
theorem tagTable_below_r : ∀ t ∈ tagTable, t.val < essey_v3_config.Domains.r.val := by
  have h : ∀ v ∈ tagTable.map (·.val), v < 21888242871839275222246405745257275088548364400416034343698204186575808495617 := by
    rw [tagTable_vals]
    decide
  intro t ht
  have hr : essey_v3_config.Domains.r.val = 21888242871839275222246405745257275088548364400416034343698204186575808495617 := by
    simp only [essey_v3_config.Domains.r, essey_v3_config.Domains.large_uint_u256_21888242871839275222246405745257275088548364400416034343698204186575808495617_val]
  rw [hr]
  exact h t.val (List.mem_map_of_mem ht)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem tag_chain_correct : essey_v4_digest_specs.Tags.tag_chain_correct := by
  unfold essey_v4_digest_specs.Tags.tag_chain_correct essey_v4_digest_specs.Tags.tag_chain_spec.ensures
  simp only [BoundedNat.lt, essey_v3_config.Domains.r,
    essey_v3_config.Domains.dom_a1, essey_v3_config.Domains.dom_a2, essey_v3_config.Domains.dom_a3,
    essey_v3_config.Domains.dom_a6, essey_v3_config.Domains.dom_js, essey_v3_config.Domains.dom_a2d,
    essey_v3_config.Domains.dom_a2o, essey_v3_config.Domains.dom_a6d, essey_v3_config.Domains.dom_a6o,
    essey_v3_config.Domains.dom_a6p, essey_v3_config.Domains.dom_act, essey_v3_config.Domains.dom_bid,
    essey_v3_config.Domains.dom_dep, essey_v3_config.Domains.dom_fee, essey_v3_config.Domains.dom_jso,
    essey_v3_config.Domains.dom_kpr, essey_v3_config.Domains.dom_req, essey_v4.Domains.dom_v4c,
    essey_v4.Domains.dom_v4d, essey_v4.Domains.dom_v4k, essey_v4.Domains.dom_v4l, essey_v3_config.Domains.dom_item,
    essey_v3_config.Domains.dom_lock, essey_v4.Domains.dom_v4px, essey_v3_config.Domains.dom_blind,
    essey_v3_config.Domains.dom_cnull, essey_v3_config.Domains.dom_dummy, essey_v3_config.Domains.dom_inull,
    essey_v3_config.Domains.dom_isalt, essey_v3_config.Domains.dom_lnull, essey_v3_config.Domains.dom_offer,
    essey_v3_config.Domains.dom_price, essey_v3_config.Domains.dom_resid, essey_v3_config.Domains.dom_round,
    essey_v3_config.Domains.dom_tsalt, essey_v4.Domains.dom_v4fault, essey_v4.Domains.dom_v4kread,
    essey_v4.Domains.dom_stcfg, essey_v4.Domains.dom_v4ctx, essey_v4.Domains.dom_v4dir, essey_v4.Domains.dom_venue,
    essey_v3_config.Domains.dom_bounds, essey_v3_config.Domains.dom_fblind, essey_v3_config.Domains.dom_health,
    essey_v3_config.Domains.dom_lblind, essey_v3_config.Domains.dom_rblind, essey_v3_config.Domains.dom_sblind,
    essey_v3_config.Domains.dom_seller, essey_v4.Domains.dom_v4krnull, essey_v4.Domains.dom_v4ctx2,
    essey_v3_config.Domains.dom_salekey, essey_v3_config.Domains.dom_cl, essey_v3_config.Domains.dom_lock_coll,
    essey_v3_config.Domains.large_uint_u256_28555911264952625_val,
    essey_v3_config.Domains.large_uint_u256_28555911264952626_val,
    essey_v3_config.Domains.large_uint_u256_28555911264952627_val,
    essey_v3_config.Domains.large_uint_u256_28555911264952630_val,
    essey_v3_config.Domains.large_uint_u256_28555911264954995_val,
    essey_v3_config.Domains.large_uint_u256_7310313283827872356_val,
    essey_v3_config.Domains.large_uint_u256_7310313283827872367_val,
    essey_v3_config.Domains.large_uint_u256_7310313283827873380_val,
    essey_v3_config.Domains.large_uint_u256_7310313283827873391_val,
    essey_v3_config.Domains.large_uint_u256_7310313283827873392_val,
    essey_v3_config.Domains.large_uint_u256_7310313283827884916_val,
    essey_v3_config.Domains.large_uint_u256_7310313283827951972_val,
    essey_v3_config.Domains.large_uint_u256_7310313283828082032_val,
    essey_v3_config.Domains.large_uint_u256_7310313283828213093_val,
    essey_v3_config.Domains.large_uint_u256_7310313283828478831_val,
    essey_v3_config.Domains.large_uint_u256_7310313283828543602_val,
    essey_v3_config.Domains.large_uint_u256_7310313283828999537_val,
    essey_v4.Domains.large_uint_u256_7310313288124216419_val,
    essey_v4.Domains.large_uint_u256_7310313288124216420_val,
    essey_v4.Domains.large_uint_u256_7310313288124216427_val,
    essey_v4.Domains.large_uint_u256_7310313288124216428_val,
    essey_v3_config.Domains.large_uint_u256_1871440200660073866605_val,
    essey_v3_config.Domains.large_uint_u256_1871440200660123870059_val,
    essey_v4.Domains.large_uint_u256_1871440201759799406712_val,
    essey_v3_config.Domains.large_uint_u256_479088691368948711124580_val,
    essey_v3_config.Domains.large_uint_u256_479088691368953040432236_val,
    essey_v3_config.Domains.large_uint_u256_479088691368957452316025_val,
    essey_v3_config.Domains.large_uint_u256_479088691368978810236012_val,
    essey_v3_config.Domains.large_uint_u256_479088691368978892811380_val,
    essey_v3_config.Domains.large_uint_u256_479088691368991695137900_val,
    essey_v3_config.Domains.large_uint_u256_479088691369004444837234_val,
    essey_v3_config.Domains.large_uint_u256_479088691369008941327205_val,
    essey_v3_config.Domains.large_uint_u256_479088691369017313814884_val,
    essey_v3_config.Domains.large_uint_u256_479088691369017481719396_val,
    essey_v3_config.Domains.large_uint_u256_479088691369026137451636_val,
    essey_v4.Domains.large_uint_u256_479088691650440683940980_val,
    essey_v4.Domains.large_uint_u256_479088691650462442938724_val,
    essey_v4.Domains.large_uint_u256_479088691650496836101735_val,
    essey_v4.Domains.large_uint_u256_479088691650508647265400_val,
    essey_v4.Domains.large_uint_u256_479088691650508647328114_val,
    essey_v4.Domains.large_uint_u256_479088691650509470070117_val,
    essey_v3_config.Domains.large_uint_u256_122646704990450883134121075_val,
    essey_v3_config.Domains.large_uint_u256_122646704990455225194737252_val,
    essey_v3_config.Domains.large_uint_u256_122646704990457436918543464_val,
    essey_v3_config.Domains.large_uint_u256_122646704990461822264503908_val,
    essey_v3_config.Domains.large_uint_u256_122646704990468419334270564_val,
    essey_v3_config.Domains.large_uint_u256_122646704990469518845898340_val,
    essey_v3_config.Domains.large_uint_u256_122646704990469531730994546_val,
    essey_v4.Domains.large_uint_u256_122646705062518385544621164_val,
    essey_v4.Domains.large_uint_u256_122646705062530213699942450_val,
    essey_v3_config.Domains.large_uint_u256_31397556477560195724971042169_val,
    essey_v3_config.Domains.large_uint_u256_8037774458254261124767736095595_val,
    essey_v3_config.Domains.large_uint_u256_8037774458254909633214026837100_val,
    essey_v3_config.Domains.large_uint_u256_21888242871839275222246405745257275088548364400416034343698204186575808495617_val]
  decide

end essey_v4_digest_specs.Tags_Proofs
export essey_v4_digest_specs.Tags_Proofs (tag_chain_correct)
