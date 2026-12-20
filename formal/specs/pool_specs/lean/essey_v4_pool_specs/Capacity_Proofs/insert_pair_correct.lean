-- sui-lean:proof-source v1
import essey_v4_pool_specs.Capacity
import Proofs.PoolTree

-- sui-lean:obligation-fingerprint v1 name=insert_pair_correct sha256=f8b95cb7488427aeb0db6c3cc7b289af2f39b4c75509ad33c3aa1c0c99b75175
namespace essey_v4_pool_specs.Capacity_Proofs

open essey_v4_pool.Merkle_tree

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem insert_pair_correct (tree : (Mutation _root_.essey_v4_pool.Merkle_tree.Tree)) (left : BoundedNat (2^256)) (right : BoundedNat (2^256)) : essey_v4_pool_specs.Capacity.insert_pair_correct tree left right :=
  by
  unfold essey_v4_pool_specs.Capacity.insert_pair_correct
  intro hna
  have hno : insert_pair.aborts tree left right = .NoAbort := by
    revert hna
    cases insert_pair.aborts tree left right <;> simp
  obtain ⟨h1, _, _, h2⟩ := Proofs.PoolTree.insert_pair_ok tree left right hno
  have h2v : (2 : BoundedNat (2^64)).val = 2 := rfl
  unfold essey_v4_pool_specs.Capacity.insert_pair_spec.ensures essey_v4_pool.Merkle_tree.next_index
  simp [BoundedNat.eq, _root_.Integer.from_u64, _root_.Integer.add, h1, h2, h2v]

end essey_v4_pool_specs.Capacity_Proofs
export essey_v4_pool_specs.Capacity_Proofs (insert_pair_correct)
