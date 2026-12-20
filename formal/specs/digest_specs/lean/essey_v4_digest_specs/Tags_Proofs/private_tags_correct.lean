-- sui-lean:proof-source v1
import essey_v4_digest_specs.Tags

-- sui-lean:obligation-fingerprint v1 name=private_tags_correct sha256=543070cdfbef54ecfb5061f861e270a7cc23d43287bb7e72838b890f637b97d3
namespace essey_v4_digest_specs.Tags_Proofs

open essey_v4_digest_specs.Tags

/-- D1 for the two private tags: `DOM_JS2` lies strictly between `dom_req` and `dom_v4c`, and `DOM_MCTX` strictly
between `dom_lock` and `dom_v4px`. Each pair is one link of `tag_chain_spec`, so neither value is any of the 53. -/
theorem private_tags_between :
    essey_v3_config.Domains.dom_req.val < essey_v4_digest_specs.Tags.dom_js2.val ∧ essey_v4_digest_specs.Tags.dom_js2.val < essey_v4.Domains.dom_v4c.val ∧
      essey_v3_config.Domains.dom_lock.val < essey_v4_digest_specs.Tags.dom_mctx.val ∧ essey_v4_digest_specs.Tags.dom_mctx.val < essey_v4.Domains.dom_v4px.val := by
  simp only [
    essey_v3_config.Domains.dom_req, essey_v3_config.Domains.dom_lock, essey_v4.Domains.dom_v4c,
    essey_v4.Domains.dom_v4px, essey_v4_digest_specs.Tags.dom_js2, essey_v4_digest_specs.Tags.dom_mctx,
    essey_v3_config.Domains.large_uint_u256_7310313283828999537_val,
    essey_v3_config.Domains.large_uint_u256_1871440200660123870059_val,
    essey_v4.Domains.large_uint_u256_7310313288124216419_val,
    essey_v4.Domains.large_uint_u256_1871440201759799406712_val,
    essey_v4_digest_specs.Tags.large_uint_u256_7310313288123446066_val,
    essey_v4_digest_specs.Tags.large_uint_u256_1871440201759651492984_val]
  decide

theorem private_tags_correct : essey_v4_digest_specs.Tags.private_tags_correct := by
  unfold essey_v4_digest_specs.Tags.private_tags_correct essey_v4_digest_specs.Tags.private_tags_spec.ensures
  simp only [BoundedNat.lt,
    essey_v3_config.Domains.dom_req, essey_v3_config.Domains.dom_lock, essey_v4.Domains.dom_v4c,
    essey_v4.Domains.dom_v4px, essey_v4_digest_specs.Tags.dom_js2, essey_v4_digest_specs.Tags.dom_mctx,
    essey_v3_config.Domains.large_uint_u256_7310313283828999537_val,
    essey_v3_config.Domains.large_uint_u256_1871440200660123870059_val,
    essey_v4.Domains.large_uint_u256_7310313288124216419_val,
    essey_v4.Domains.large_uint_u256_1871440201759799406712_val,
    essey_v4_digest_specs.Tags.large_uint_u256_7310313288123446066_val,
    essey_v4_digest_specs.Tags.large_uint_u256_1871440201759651492984_val]
  decide

end essey_v4_digest_specs.Tags_Proofs
export essey_v4_digest_specs.Tags_Proofs (private_tags_correct)
