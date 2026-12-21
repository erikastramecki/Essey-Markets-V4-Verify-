import Proofs.RollTree

/-! The active tree's ring over call sequences: while a pool's tree number is not 0, its active tree's `roots` has at
most 30 slots. `merkle_tree::new` builds 30 (`merkle_tree.move:42-48`), `insert_pair` overwrites one slot
(`merkle_tree.move:70`), and only `roll_tree` adds an active tree (`pool.move:636-648`). This discharges
`roll_tree_known_root`'s `hlen` on every pool reached from a fresh one. -/
namespace Proofs.RollRing

open essey_v4_pool.Pool Proofs.PoolFrame Proofs.PoolSpend Proofs.PoolTree Proofs.PoolAdmin Proofs.PoolInv
open Proofs.RollTree
open essey_v4_pool.Merkle_tree (Tree)

variable (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t]

/-- The `insert_pair` loop writes `filled` per level, then one `roots` slot: the ring keeps its length. -/
theorem insert_pair_loop_roots : ∀ (n : Nat) (t0 : Mutation Tree) (i : BoundedNat (2^64))
    (node : BoundedNat (2^256)) (pos idx : BoundedNat (2^64)),
    t0.val.levels.val - i.val ≤ n → i.val < 2^64 - 1 →
    (essey_v4_pool.Merkle_tree.insert_pair.while_0 t0 i node pos idx).2.val.roots.length =
      t0.val.roots.length := by
  intro n
  induction n with
  | zero =>
    intro t0 i node pos idx hk hi
    have hadd : (BoundedNat.add i 1).val = i.val + 1 := add_one_val i (by omega)
    have hlt : BoundedNat.lt (BoundedNat.add i 1) t0.val.levels = false := by
      unfold BoundedNat.lt
      rw [hadd]
      cases h : Nat.blt (i.val + 1) t0.val.levels.val
      · rfl
      · rw [Nat.blt_eq] at h; omega
    rw [essey_v4_pool.Merkle_tree.insert_pair.while_0.eq_1]
    simp [hlt, essey_v4_pool.Merkle_tree.insert_pair.while_0.after]
  | succ n ih =>
    intro t0 i node pos idx hk hi
    have hadd : (BoundedNat.add i 1).val = i.val + 1 := add_one_val i (by omega)
    rw [essey_v4_pool.Merkle_tree.insert_pair.while_0.eq_1]
    by_cases hlt : BoundedNat.lt (BoundedNat.add i 1) t0.val.levels = true
    · have hL := t0.val.levels.property
      have hlv : i.val + 1 < t0.val.levels.val := by
        simp [BoundedNat.lt, hadd] at hlt; omega
      simp only [hlt, if_true]
      split
      · have h := ih (Prover.Mutation.Mutation.set t0
          { t0.val with filled := List.set t0.val.filled (BoundedNat.add i 1).val node })
          (BoundedNat.add i 1)
        simpa using h _ _ idx (by simp [hadd]; omega) (by simp [hadd]; omega)
      · exact ih t0 (BoundedNat.add i 1) _ _ idx (by simp [hadd]; omega) (by simp [hadd]; omega)
    · simp only [Bool.not_eq_true] at hlt
      simp [hlt, essey_v4_pool.Merkle_tree.insert_pair.while_0.after]

/-- One `insert_pair` never lengthens the ring (a full tree gives the default tree, with no roots). -/
theorem pairStep_roots_le (tr : Tree) (left right : BoundedNat (2^256)) :
    (pairStep tr left right).roots.length ≤ tr.roots.length := by
  unfold pairStep essey_v4_pool.Merkle_tree.insert_pair
  dsimp only
  split
  · exact Nat.le_of_eq (insert_pair_loop_roots _ _ _ _ _ _ (Nat.sub_le _ _) (by decide))
  · exact Nat.zero_le _

theorem foldPairs_roots_le (leaves : List (BoundedNat (2^256))) :
    ∀ (k : Nat) (i : BoundedNat (2^64)) (tr : Tree), (foldPairs leaves k i tr).roots.length ≤ tr.roots.length
  | 0, _, _ => Nat.le_refl _
  | k + 1, _, _ => Nat.le_trans (foldPairs_roots_le leaves k _ _) (pairStep_roots_le _ _ _)

/-- `b` in `w'` has the tree number of `a` in `w`, and an active ring no longer. -/
def TreeLe (a : Pool t) (w : World) (b : Pool t) (w' : World) : Prop :=
  (tree_no t b w').1 = (tree_no t a w).1 ∧ (active t b w').1.roots.length ≤ (active t a w).1.roots.length

theorem treeLe_trans {a b c : Pool t} {w w' w'' : World} (h1 : TreeLe t a w b w') (h2 : TreeLe t b w' c w'') :
    TreeLe t a w c w'' :=
  ⟨h2.1.trans h1.1, Nat.le_trans h2.2 h1.2⟩

theorem treeLe_df {a b : Pool t} {w w' : World} (hid : b.id = a.id) (htree : b.tree = a.tree)
    (hdf : w'.df_entries = w.df_entries) : TreeLe t a w b w' :=
  ⟨tree_no_df t a b w w' hid hdf, Nat.le_of_eq (by rw [active_df t a b w w' hid htree hdf])⟩

theorem treeLe_same {a b : Pool t} {w w' : World} (h : Same t a w b w') : TreeLe t a w b w' :=
  ⟨tree_no_at t a b w w' h.1 (treeAt_of_treeOf h.2.2 a.id),
    Nat.le_of_eq (by rw [active_at t a b w w' h.1 h.2.1 (treeAt_of_treeOf h.2.2 a.id)])⟩

theorem insert_leaves_le (p : Mutation (Pool t)) (leaves : List (BoundedNat (2^256)))
    (encs : List (List (BoundedNat (2^8)))) (world : World)
    (h : insert_leaves.aborts t p leaves encs world = .NoAbort)
    (hn : (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val + 2 < 2^64)
    (he : (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val % 2 = 0) :
    TreeLe t p.val world (insert_leaves t p leaves encs world).1.val (insert_leaves t p leaves encs world).2 := by
  obtain ⟨h1, _, h3⟩ := insert_leaves_tree t p leaves encs world h hn he
  exact ⟨h1, by rw [h3]; exact foldPairs_roots_le _ _ _ _⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem joinsplit_le (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer_fee : BoundedNat (2^64))
    (recipient relayer : Address) (public_amount : BoundedNat (2^256)) (encs : List (List (BoundedNat (2^8))))
    (kind : BoundedNat (2^8)) (clock : _root_.Clock.Clock) (world : World)
    (h : joinsplit.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient
      relayer public_amount encs kind clock world = .NoAbort) :
    TreeLe t p.val world (joinsplit t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient
      relayer public_amount encs kind clock world).1.val (joinsplit t p cfg proof root n0 n1 outs eph_x eph_y fee_ct
      fee_commit relayer_fee recipient relayer public_amount encs kind clock world).2 := by
  obtain ⟨_, _, hfee, hrel, hlen, hroom, _, _, _, hins⟩ := joinsplit_noabort t p cfg proof root n0 n1 outs eph_x
    eph_y fee_ct fee_commit relayer_fee recipient relayer public_amount encs kind clock world h
  have hlen' := len_small outs 4 (by decide) hlen
  have hl4 : (_root_.MoveVector.length (BoundedNat (2^256)) outs).val = 4 := by
    have h4 : (4 : BoundedNat (2^64)).val = 4 := rfl
    simpa [BoundedNat.eq, h4] using hlen
  obtain ⟨r1, _, r3⟩ := insert_leaves_tree t _ outs encs _ hins hlen' (by rw [hl4])
  obtain ⟨s1, s2, s3⟩ := mark_spent_same t p root n0 n1 world
  unfold joinsplit TreeLe
  simp only [hfee, hrel, hlen, hroom, ↓reduceIte, room_for_world, check_spend_world, accept_fee_world,
    ext_hash_world, verify_world]
  rw [r1, r3, tree_no_df t _ _ _ _ s1 s3, active_df t _ _ _ _ s1 s2 s3]
  exact ⟨rfl, foldPairs_roots_le _ _ _ _⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem joinsplit2_le (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64))
    (encs : List (List (BoundedNat (2^8)))) (now_s : BoundedNat (2^64)) (cap_ct : List (BoundedNat (2^256)))
    (clock : _root_.Clock.Clock) (world : World)
    (h : joinsplit2.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      now_s cap_ct clock world = .NoAbort) :
    TreeLe t p.val world (joinsplit2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee
      encs now_s cap_ct clock world).1.val (joinsplit2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit
      relayer relayer_fee encs now_s cap_ct clock world).2 := by
  obtain ⟨_, hfee, hrel, hlen, hcap, _, _, _, hroom, _, _, _, _, hins⟩ := joinsplit2_noabort t p cfg proof root n0
    n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct clock world h
  have hlen' := len_small outs 4 (by decide) hlen
  have hl4 : (_root_.MoveVector.length (BoundedNat (2^256)) outs).val = 4 := by
    have h4 : (4 : BoundedNat (2^64)).val = 4 := rfl
    simpa [BoundedNat.eq, h4] using hlen
  obtain ⟨r1, _, r3⟩ := insert_leaves_tree t _ outs encs _ hins hlen' (by rw [hl4])
  obtain ⟨s1, s2, s3⟩ := mark_spent_same t p root n0 n1 world
  unfold joinsplit2 TreeLe
  simp only [hfee, hrel, hlen, hcap, hroom, ↓reduceIte, room_for_world, check_spend_world, accept_fee_world,
    ext_hash_world, verify_world, _root_.Event.emit, tree_no_bump, active_bump]
  rw [r1, r3, tree_no_df t _ _ _ _ s1 s3, active_df t _ _ _ _ s1 s2 s3]
  exact ⟨rfl, foldPairs_roots_le _ _ _ _⟩

theorem transfer_le (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64))
    (encs : List (List (BoundedNat (2^8)))) (clock : _root_.Clock.Clock)
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address) (ge : Bool)
    (h : transfer.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      clock ctx world ga ge = .NoAbort) :
    TreeLe t p.val world (transfer t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee
      encs clock ctx world ga ge).1.val (transfer t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer
      relayer_fee encs clock ctx world ga ge).2.2.1 := by
  unfold transfer.aborts at h
  obtain ⟨hjs, hp⟩ := ar_bind h
  obtain ⟨q1, q2, q3⟩ := pay_same t _ _ _ _ _ _ _ hp
  unfold transfer
  exact treeLe_trans t (joinsplit_le t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hjs) (treeLe_df t q1 q2 q3)

theorem transfer2_le (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64))
    (encs : List (List (BoundedNat (2^8)))) (now_s : BoundedNat (2^64)) (cap_ct : List (BoundedNat (2^256)))
    (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address)
    (ge : Bool)
    (h : transfer2.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      now_s cap_ct clock ctx world ga ge = .NoAbort) :
    TreeLe t p.val world (transfer2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee
      encs now_s cap_ct clock ctx world ga ge).1.val (transfer2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct
      fee_commit relayer relayer_fee encs now_s cap_ct clock ctx world ga ge).2.2.1 := by
  unfold transfer2.aborts at h
  obtain ⟨hjs, hp⟩ := ar_bind h
  obtain ⟨q1, q2, q3⟩ := pay_same t _ _ _ _ _ _ _ hp
  unfold transfer2
  exact treeLe_trans t (joinsplit2_le t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hjs) (treeLe_df t q1 q2 q3)

theorem withdraw_le (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (amount : BoundedNat (2^64))
    (recipient relayer : Address) (relayer_fee : BoundedNat (2^64)) (encs : List (List (BoundedNat (2^8))))
    (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address)
    (ge : Bool)
    (h : withdraw.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer
      relayer_fee encs clock ctx world ga ge = .NoAbort) :
    TreeLe t p.val world (withdraw t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer
      relayer_fee encs clock ctx world ga ge).1.val (withdraw t p cfg proof root n0 n1 outs eph_x eph_y fee_ct
      fee_commit amount recipient relayer relayer_fee encs clock ctx world ga ge).2.2.1 := by
  unfold withdraw.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [assert_denom_world] at h
  obtain ⟨hge1, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨hge2, h⟩ := ar_if h
  unfold withdraw.aborts.cont_0.cont_0 at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hjs, h⟩ := ar_bind h
  obtain ⟨hp1, hp2⟩ := ar_bind h
  obtain ⟨q1, q2, q3⟩ := pay_same t _ _ _ _ _ _ _ hp1
  obtain ⟨r1, r2, r3⟩ := pay_same t _ _ _ _ _ _ _ hp2
  unfold withdraw
  simp only [assert_denom_world, hge1, hge2, ↓reduceIte]
  exact treeLe_trans t (treeLe_trans t (joinsplit_le t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hjs)
    (treeLe_df t q1 q2 q3)) (treeLe_df t r1 r2 r3)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem deposit_le (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (coin : _root_.Coin.Coin t) (proof : List (BoundedNat (2^8)))
    (note fee_note eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (enc_note enc_fee : List (BoundedNat (2^8)))
    (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext) (world : World)
    (h : deposit.aborts t p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx
      world = .NoAbort) :
    TreeLe t p.val world (deposit t p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
      ctx world).1.val (deposit t p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
      ctx world).2.2 := by
  unfold deposit.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [assert_denom_world] at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  unfold deposit.aborts.cont_0 at h
  simp only [accept_fee_world] at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  unfold deposit
  simp only [assert_denom_world, room_for_world, hroom, ↓reduceIte]
  refine treeLe_trans t (treeLe_df t (by simp) (by simp)
    (by simp [verify_world, accept_fee_world, _root_.Coin.into_balance]))
    (insert_leaves_le t _ _ _ _ ?_ (len_pair _ _ _) (len_pair_even _ _ _))
  simpa [verify_world, accept_fee_world, _root_.Coin.into_balance] using h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem faucet_grant_le (p : Mutation (Pool t)) (cap : FaucetCap)
    (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t) (proof : List (BoundedNat (2^8)))
    (note fee_note eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (enc_note enc_fee : List (BoundedNat (2^8)))
    (clock : _root_.Clock.Clock) (world : World)
    (h : faucet_grant.aborts t p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
      world = .NoAbort) :
    TreeLe t p.val world (faucet_grant t p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee
      clock world).1.val (faucet_grant t p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee
      clock world).2 := by
  unfold faucet_grant.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [faucet_grant_value_world] at h
  obtain ⟨hge, h⟩ := ar_if h
  unfold faucet_grant.aborts.cont_0 at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  unfold faucet_grant.aborts.cont_0.cont_0 at h
  simp only [accept_fee_world] at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  unfold faucet_grant
  simp only [faucet_grant_value_world, room_for_world, hge, hroom, ↓reduceIte]
  refine treeLe_trans t (treeLe_df t (by simp) (by simp) (by simp [verify_world, accept_fee_world]))
    (insert_leaves_le t _ _ _ _ ?_ (len_pair _ _ _) (len_pair_even _ _ _))
  simpa [verify_world, accept_fee_world] using h

theorem room_spend_le (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (root n0 n1 : BoundedNat (2^256))
    (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (world : World)
    (h : room_spend.aborts t w p x root n0 n1 leaves encs world = .NoAbort) :
    TreeLe t p.val world (room_spend t w p x root n0 n1 leaves encs world).1.val
      (room_spend t w p x root n0 n1 leaves encs world).2 := by
  obtain ⟨hcap, -, -, -, -, he⟩ := room_spend_ins t w p x root n0 n1 leaves encs world h
  unfold room_spend.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  obtain ⟨_, hil⟩ := ar_bind h
  have hn : (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val + 2 < 2^64 := by omega
  obtain ⟨m1, m2, m3⟩ := mark_spent_same t p root n0 n1 world
  unfold room_spend
  simp only [room_for_world, hroom, ↓reduceIte]
  exact treeLe_trans t (treeLe_df t m1 m2 m3) (insert_leaves_le t _ leaves encs _ hil hn he)

theorem room_apply_le (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (root : BoundedNat (2^256))
    (nulls leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (world : World)
    (h : room_apply.aborts t w p x root nulls leaves encs world = .NoAbort) :
    TreeLe t p.val world (room_apply t w p x root nulls leaves encs world).1.val
      (room_apply t w p x root nulls leaves encs world).2 := by
  unfold room_apply.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hn2, h⟩ := ar_if h
  obtain ⟨hl4, h⟩ := ar_if h
  obtain ⟨hlo, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, hil⟩ := ar_bind h
  have he := leaves_ok_even leaves encs hlo
  have h4 := len_val leaves 4 hl4
  have hn : (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val + 2 < 2^64 := by rw [h4]; decide
  obtain ⟨m1, m2, m3⟩ := mark_spent_same t p root (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls
    (0 : BoundedNat (2^64))) (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (1 : BoundedNat (2^64))) world
  unfold room_apply
  simp only [hn2, hl4, room_for_world, hroom, ↓reduceIte]
  exact treeLe_trans t (treeLe_df t m1 m2 m3) (insert_leaves_le t _ leaves encs _ hil hn he)

theorem room_lock_spend_le (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (root n0 n1 change fee_note : BoundedNat (2^256)) (enc_change enc_fee : List (BoundedNat (2^8)))
    (world : World)
    (h : room_lock_spend.aborts t w p x room root n0 n1 change fee_note enc_change enc_fee world = .NoAbort) :
    TreeLe t p.val world (room_lock_spend t w p x room root n0 n1 change fee_note enc_change enc_fee world).1.val
      (room_lock_spend t w p x room root n0 n1 change fee_note enc_change enc_fee world).2 := by
  unfold room_lock_spend.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hlo, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hil, _⟩ := ar_bind h
  have he := leaves_ok_even _ _ hlo
  obtain ⟨m1, m2, m3⟩ := mark_spent_same t p root n0 n1 world
  obtain ⟨c1, c2⟩ := credit_reserved_fields t (insert_leaves t (mark_spent t p root n0 n1 world).1
    _ _ (mark_spent t p root n0 n1 world).2).1 room (1 : BoundedNat (2^64))
  unfold room_lock_spend
  simp only [room_for_world, hroom, ↓reduceIte]
  exact treeLe_trans t (treeLe_trans t (treeLe_df t m1 m2 m3) (insert_leaves_le t _ _ _ _ hil (len_pair _ _ _) he))
    (treeLe_df t c1 c2 rfl)

theorem room_insert_le (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (from_reserved : BoundedNat (2^64))
    (world : World) (h : room_insert.aborts t w p x room leaves encs from_reserved world = .NoAbort) :
    TreeLe t p.val world (room_insert t w p x room leaves encs from_reserved world).1.val
      (room_insert t w p x room leaves encs from_reserved world).2 := by
  obtain ⟨-, hcap, -, -, -, -, he⟩ := room_insert_ins t w p x room leaves encs from_reserved world h
  unfold room_insert.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hres, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  obtain ⟨hil, _⟩ := ar_bind h
  have hn : (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val + 2 < 2^64 := by omega
  obtain ⟨d1, d2⟩ := debit_reserved_fields t (insert_leaves t p leaves encs world).1 room from_reserved
  unfold room_insert
  simp only [hres, room_for_world, hroom, ↓reduceIte]
  exact treeLe_trans t (insert_leaves_le t _ leaves encs _ hil hn he) (treeLe_df t d1 d2 rfl)

theorem room_heartbeat_le (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (world : World)
    (h : room_heartbeat.aborts t w p x room leaves encs world = .NoAbort) :
    TreeLe t p.val world (room_heartbeat t w p x room leaves encs world).1.val
      (room_heartbeat t w p x room leaves encs world).2 := by
  unfold room_heartbeat.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hlo, h⟩ := ar_bind h
  obtain ⟨hl2, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hge, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hil, _⟩ := ar_bind h
  have he := leaves_ok_even leaves encs hlo
  have h2 := len_val leaves 2 hl2
  have hn : (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val + 2 < 2^64 := by rw [h2]; decide
  obtain ⟨d1, d2⟩ := debit_reserved_fields t p room (1 : BoundedNat (2^64))
  obtain ⟨c1, c2⟩ := credit_reserved_fields t (insert_leaves t (debit_reserved t p room 1) leaves encs world).1
    room (1 : BoundedNat (2^64))
  unfold room_heartbeat
  simp only [hl2, hge, room_for_world, hroom, ↓reduceIte]
  exact treeLe_trans t (treeLe_trans t (treeLe_df t d1 d2 rfl) (insert_leaves_le t _ leaves encs _ hil hn he))
    (treeLe_df t c1 c2 rfl)

/-- `merkle_tree::new`'s third loop pushes one root per slot up to 30 (`merkle_tree.move:42-48`). -/
theorem merkle_loop2_roots (lv : BoundedNat (2^64)) (r : BoundedNat (2^256)) (f z : List (BoundedNat (2^256)))
    (w : World) : ∀ (k : Nat) (i : BoundedNat (2^64)) (roots : List (BoundedNat (2^256))), 30 - i.val ≤ k →
    roots.length ≤ i.val → i.val ≤ 30 →
    (_root_.essey_v4_pool.Merkle_tree.new.while_2 i roots lv r f z w).1.roots.length ≤ 30 := by
  intro k
  induction k with
  | zero =>
    intro i roots hk hl hi
    rw [_root_.essey_v4_pool.Merkle_tree.new.while_2.eq_1]
    have hlt : BoundedNat.lt i (30 : BoundedNat (2^64)) = false := by
      cases h : BoundedNat.lt i (30 : BoundedNat (2^64))
      · rfl
      · have := lt_val h
        have h30 : (30 : BoundedNat (2^64)).val = 30 := rfl
        omega
    simp only [hlt, Bool.false_eq_true, if_false, _root_.essey_v4_pool.Merkle_tree.new.while_2.after]
    omega
  | succ k ih =>
    intro i roots hk hl hi
    rw [_root_.essey_v4_pool.Merkle_tree.new.while_2.eq_1]
    cases hlt : BoundedNat.lt i (30 : BoundedNat (2^64))
    · simp only [Bool.false_eq_true, if_false, _root_.essey_v4_pool.Merkle_tree.new.while_2.after]
      omega
    · simp only [if_true]
      have := lt_val hlt
      have h30 : (30 : BoundedNat (2^64)).val = 30 := rfl
      have hv := add_one_val i (by omega)
      apply ih
      · rw [hv]; omega
      · simp [_root_.MoveVector.push_back, Prover.Mutation.Mutation.val_ofLocal, hv]; omega
      · rw [hv]; omega

theorem merkle_loop1_roots (lv : BoundedNat (2^64)) (r : BoundedNat (2^256)) (z : List (BoundedNat (2^256)))
    (w : World) : ∀ (k : Nat) (f : List (BoundedNat (2^256))) (i : BoundedNat (2^64)),
    (_root_.MoveVector.length (BoundedNat (2^256)) z).val - i.val ≤ k →
    (_root_.essey_v4_pool.Merkle_tree.new.while_1 f i lv r z w).1.roots.length ≤ 30 := by
  intro k
  induction k with
  | zero =>
    intro f i hk
    rw [_root_.essey_v4_pool.Merkle_tree.new.while_1.eq_1]
    cases hlt : BoundedNat.lt i (_root_.MoveVector.length (BoundedNat (2^256)) z)
    · simp only [Bool.false_eq_true, if_false, _root_.essey_v4_pool.Merkle_tree.new.while_1.after]
      exact merkle_loop2_roots lv r f z w _ _ _ (Nat.le_refl _) (Nat.zero_le _) (by decide)
    · have := lt_val hlt
      omega
  | succ k ih =>
    intro f i hk
    rw [_root_.essey_v4_pool.Merkle_tree.new.while_1.eq_1]
    cases hlt : BoundedNat.lt i (_root_.MoveVector.length (BoundedNat (2^256)) z)
    · simp only [Bool.false_eq_true, if_false, _root_.essey_v4_pool.Merkle_tree.new.while_1.after]
      exact merkle_loop2_roots lv r f z w _ _ _ (Nat.le_refl _) (Nat.zero_le _) (by decide)
    · simp only [if_true]
      have := lt_val hlt
      have hb := (_root_.MoveVector.length (BoundedNat (2^256)) z).property
      apply ih
      rw [add_one_val i (by omega)]
      omega

theorem merkle_loop0_roots (lv : BoundedNat (2^64)) (w : World) : ∀ (k : Nat) (i : BoundedNat (2^64))
    (z : List (BoundedNat (2^256))), lv.val - i.val ≤ k → i.val + 1 < 2^64 →
    (_root_.essey_v4_pool.Merkle_tree.new.while_0 i z lv w).1.roots.length ≤ 30 := by
  intro k
  induction k with
  | zero =>
    intro i z hk hi
    rw [_root_.essey_v4_pool.Merkle_tree.new.while_0.eq_1]
    cases hlt : BoundedNat.lt (BoundedNat.add i (1 : BoundedNat (2^64))) lv
    · simp only [Bool.false_eq_true, if_false, _root_.essey_v4_pool.Merkle_tree.new.while_0.after]
      exact merkle_loop1_roots _ _ _ w _ _ _ (Nat.le_refl _)
    · have := lt_val hlt
      rw [add_one_val i hi] at this
      omega
  | succ k ih =>
    intro i z hk hi
    rw [_root_.essey_v4_pool.Merkle_tree.new.while_0.eq_1]
    cases hlt : BoundedNat.lt (BoundedNat.add i (1 : BoundedNat (2^64))) lv
    · simp only [Bool.false_eq_true, if_false, _root_.essey_v4_pool.Merkle_tree.new.while_0.after]
      exact merkle_loop1_roots _ _ _ w _ _ _ (Nat.le_refl _)
    · simp only [if_true]
      have := lt_val hlt
      have hb := lv.property
      rw [add_one_val i hi] at this
      apply ih
      · rw [add_one_val i hi]
        omega
      · rw [add_one_val i hi]
        omega

/-- `merkle_tree::new(20)`, the tree `roll_tree` adds, has at most 30 roots. -/
theorem merkle_new_roots (w : World) : (_root_.essey_v4_pool.Merkle_tree.new 20 w).1.roots.length ≤ 30 := by
  unfold _root_.essey_v4_pool.Merkle_tree.new
  have hz : (_root_.essey_v4_pool.Merkle_tree.zero_leaf w).2 = w := rfl
  rcases hZ : _root_.essey_v4_pool.Merkle_tree.zero_leaf w with ⟨a, w1⟩
  rw [hZ] at hz
  simp only at hz
  subst hz
  have hg : BoundedNat.gt (20 : BoundedNat (2^64)) (0 : BoundedNat (2^64)) = true := rfl
  have hl : BoundedNat.le (20 : BoundedNat (2^64)) (32 : BoundedNat (2^64)) = true := rfl
  simp only [hg, hl, if_true]
  exact merkle_loop0_roots _ _ _ _ _ (Nat.le_refl _) (by decide)

/-- The invariant: while the tree number is not 0, the active ring has at most 30 roots. -/
def RingOk (p : Pool t) (w : World) : Prop :=
  BoundedNat.eq (tree_no t p w).1 (0 : BoundedNat (2^64)) = false → (active t p w).1.roots.length ≤ 30

theorem ringOk_of_le {a b : Pool t} {w w' : World} (h : TreeLe t a w b w') (ha : RingOk t a w) : RingOk t b w' :=
  fun hz => by
    rw [h.1] at hz
    exact Nat.le_trans h.2 (ha hz)

theorem ring_rolled (q : Pool t) (v : World) (tr : Tree) (E : Type) [BEq E] [Inhabited E] (e : E)
    (htr : tr.roots.length ≤ 30) :
    RingOk t q (_root_.Event.emit E e (_root_.Dynamic_field.set ActiveTreeKey Tree q.id { dummy_field := false } tr
      v)) := by
  intro hz
  rw [active_eq]
  simp only [hz, Bool.false_eq_true, if_false]
  rw [borrow_rolled]
  exact htr

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- `roll_tree` (`pool.move:636-648`) leaves the invariant holding, with no assumption on the state before: the new
active tree is `merkle_tree::new(20)`. -/
theorem roll_tree_ring (p : Mutation (Pool t)) (world : World) (h : roll_tree.aborts t p world = .NoAbort) :
    RingOk t (roll_tree t p world).1.val (roll_tree t p world).2 := by
  unfold roll_tree.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, _⟩ := ar_if h
  unfold roll_tree
  simp only [room_for_world, hroom, ↓reduceIte]
  repeat' split
  all_goals simp only [Prover.Mutation.Mutation.val_set, Prover.Mutation.Mutation.val_borrowField,
    merkle_new_world, tree_no_world, _root_.Dynamic_field.add_eq_set]
  all_goals exact ring_rolled t _ _ _ _ _ (merkle_new_roots _)

/-- The invariant, one call: every function of `pool.move` that takes `&mut Pool` and returns keeps it. -/
theorem step_ring {a b : Pool t} {w w' : World} (h : Proofs.PoolSpend.Step t a w b w') (ha : RingOk t a w) :
    RingOk t b w' := by
  cases h
  · exact ringOk_of_le t (treeLe_same t (allow_room_same t _ _ _ _)) ha
  · exact ringOk_of_le t (treeLe_same t (deny_room_same t _ _ _ _)) ha
  · exact ringOk_of_le t (treeLe_same t (migrate_same t _ _ _ (by assumption))) ha
  · exact ringOk_of_le t (treeLe_same t (set_faucet_grant_same t _ _ _ _ (by assumption))) ha
  · exact ringOk_of_le t (treeLe_same t (set_edge_fee_cfg_same t _ _ _ _ (by assumption))) ha
  · exact ringOk_of_le t (treeLe_same t (set_mode_same t _ _ _ _ (by assumption))) ha
  · exact ringOk_of_le t (treeLe_same t (fund_faucet_same t _ _ _ _)) ha
  · exact ringOk_of_le t (treeLe_same t (take_faucet_same t _ _ _ _ (by assumption))) ha
  · exact ringOk_of_le t (treeLe_same t (pin_vk_same t _ _ _ _ (by assumption))) ha
  · exact ringOk_of_le t (deposit_le t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)) ha
  · exact ringOk_of_le t (faucet_grant_le t _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)) ha
  · exact ringOk_of_le t (transfer_le t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)) ha
  · exact ringOk_of_le t (transfer2_le t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)) ha
  · exact ringOk_of_le t (withdraw_le t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)) ha
  · exact ringOk_of_le t (room_lock_spend_le t _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)) ha
  · exact ringOk_of_le t (room_spend_le t _ _ _ _ _ _ _ _ _ (by assumption)) ha
  · exact ringOk_of_le t (room_apply_le t _ _ _ _ _ _ _ _ (by assumption)) ha
  · exact ringOk_of_le t (room_insert_le t _ _ _ _ _ _ _ _ (by assumption)) ha
  · exact ringOk_of_le t (room_heartbeat_le t _ _ _ _ _ _ _ (by assumption)) ha
  · exact ringOk_of_le t (treeLe_same t (room_reserve_same t _ _ _ _ _ _ (by assumption))) ha
  · exact ringOk_of_le t (treeLe_same t (room_release_same t _ _ _ _ _ _ (by assumption))) ha
  · exact ringOk_of_le t (treeLe_same t (room_pay_relayer_same t _ _ _ _ _ _ _ _ (by assumption)).1) ha
  · exact roll_tree_ring t _ _ (by assumption)

/-- The invariant over call sequences whose outside changes satisfy `TreeFrame`. -/
theorem steps_ring {a b : Pool t} {w w' : World} (h : TreeSteps t a w b w') (ha : RingOk t a w) :
    RingOk t b w' := by
  induction h with
  | refl => exact ha
  | tail _ hstep ih => exact step_ring t hstep (ih ha)
  | outside _ hf ih =>
    unfold TreeFrame at hf
    exact ringOk_of_le t ⟨tree_no_at t _ _ _ _ rfl hf, Nat.le_of_eq (by rw [active_at t _ _ _ _ rfl rfl hf])⟩
      (ih ha)

/-- A pool with no `TreeNoKey` field (as `create` leaves it, `Proofs.PoolInv.Fresh`) is at tree 0. -/
theorem ring_fresh (p : Pool t) (w : World)
    (hno : (_root_.Dynamic_field.has TreeNoKey p.id { dummy_field := false } w).1 = false) : RingOk t p w := by
  intro hz
  have h0 : (tree_no t p w).1 = 0 := by
    rw [tree_no_fst, hno]
    rfl
  rw [h0] at hz
  cases hz

/-- L1.4 on reachable pools: on a pool reached from a fresh one by calls whose outside changes satisfy `TreeFrame`,
every root `known_root` accepts before a returning `roll_tree` it still accepts after, with no premise on the ring. -/
theorem roll_tree_known_root_reach {a : Pool t} {w : World} (p : Mutation (Pool t)) (world : World)
    (hs : TreeSteps t a w p.val world)
    (hno : (_root_.Dynamic_field.has TreeNoKey a.id { dummy_field := false } w).1 = false)
    (h : roll_tree.aborts t p world = .NoAbort) (r : BoundedNat (2^256))
    (hr : (known_root t p.val r world).1 = true) :
    (known_root t (roll_tree t p world).1.val r (roll_tree t p world).2).1 = true :=
  roll_tree_known_root t p world h (fun hz => by
    have := steps_ring t hs (ring_fresh t a w hno) hz
    omega) r hr

end Proofs.RollRing
