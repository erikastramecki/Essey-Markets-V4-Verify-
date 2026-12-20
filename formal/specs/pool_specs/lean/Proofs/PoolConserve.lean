import essey_v4_pool.Pool
import Proofs.PoolFrame
import Proofs.PoolSpend
import essey_v4_pool_specs.Deposit_Proofs.deposit_correct
import essey_v4_pool_specs.Deposit_Proofs.faucet_grant_correct
import essey_v4_pool_specs.Transfer_Proofs.transfer_correct
import essey_v4_pool_specs.Transfer_Proofs.transfer2_correct
import essey_v4_pool_specs.Withdraw_Proofs.withdraw_correct

/-! Coin conservation of `pool.move` over call sequences (L1.6): what each function that takes `&mut Pool` does to
`balance` and `faucet`, and the sum of those effects over any sequence of calls that return. -/
namespace Proofs.PoolConserve

open essey_v4_pool.Pool Proofs.PoolFrame Proofs.PoolSpend
open essey_v4_pool_specs.Deposit_Proofs essey_v4_pool_specs.Transfer_Proofs essey_v4_pool_specs.Withdraw_Proofs

variable (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t]

/-- `b` holds the coin `a` held, in both buckets. -/
def Held (a b : Pool t) : Prop := b.balance = a.balance ∧ b.faucet = a.faucet

/-- `b` carries the reservations `a` carried: the total and the per-room table. -/
def Booked (a b : Pool t) : Prop := b.reserved_pairs = a.reserved_pairs ∧ b.room_reserved = a.room_reserved

def Same (a b : Pool t) : Prop := Held t a b ∧ Booked t a b

omit [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t] in
theorem same_refl (a : Pool t) : Same t a a := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

omit [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t] in
theorem same_trans {a b c : Pool t} (h1 : Same t a b) (h2 : Same t b c) : Same t a c :=
  ⟨⟨h2.1.1.trans h1.1.1, h2.1.2.trans h1.1.2⟩, ⟨h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩⟩

theorem mark_spent_same (p : Mutation (Pool t)) (root n0 n1 : BoundedNat (2^256)) (world : World) :
    Same t p.val (mark_spent t p root n0 n1 world).1.val := by
  unfold Same Held Booked mark_spent
  simp

/-- The insert loop over an even leaf count, from an even index, writes none of the four fields. -/
theorem insert_loop_same (bal fau : _root_.Balance.Balance t) (rp : BoundedNat (2^64))
    (rr : _root_.Table.Table _root_.Object.ID (BoundedNat (2^64))) : ∀ (k : Nat) (p : Mutation (Pool t))
    (i : BoundedNat (2^64)) (w : World) (pid : _root_.Object.ID) (n base : BoundedNat (2^64))
    (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (w0 : World),
    n.val - i.val ≤ k → n.val % 2 = 0 → i.val % 2 = 0 → p.val.balance = bal → p.val.faucet = fau →
    p.val.reserved_pairs = rp → p.val.room_reserved = rr →
    (insert_leaves.while_0 t p i w pid n base leaves encs w0).1.val.balance = bal ∧
    (insert_leaves.while_0 t p i w pid n base leaves encs w0).1.val.faucet = fau ∧
    (insert_leaves.while_0 t p i w pid n base leaves encs w0).1.val.reserved_pairs = rp ∧
    (insert_leaves.while_0 t p i w pid n base leaves encs w0).1.val.room_reserved = rr := by
  intro k
  induction k with
  | zero =>
    intro p i w pid n base leaves encs w0 hk hn hi hb hf hp hr
    have hlt : BoundedNat.lt i n = false := by
      unfold BoundedNat.lt
      cases h : Nat.blt i.val n.val
      · rfl
      · rw [Nat.blt_eq] at h; omega
    rw [insert_leaves.while_0.eq_1]
    simp [hlt, insert_leaves.while_0.after, hb, hf, hp, hr]
  | succ k ih =>
    intro p i w pid n base leaves encs w0 hk hn hi hb hf hp hr
    rw [insert_leaves.while_0.eq_1]
    by_cases hlt : BoundedNat.lt i n = true
    · have hiv : i.val < n.val := by
        simpa [BoundedNat.lt] using hlt
      have hbd := n.property
      have hadd : (BoundedNat.add i (2 : BoundedNat (2^64))).val = i.val + 2 := by
        have h2 : (2 : BoundedNat (2^64)).val = 2 := rfl
        simp only [BoundedNat.add, h2]
        simp only [show (2:Nat)^64 > 0 by decide, dite_true]
        exact Nat.mod_eq_of_lt (by omega)
      rcases hA : active_mut t p w with ⟨tm, p2, w3⟩
      have hp2 : p2 = p := by
        have h := active_mut_pool t p w
        rw [hA] at h
        exact h
      subst hp2
      simp only [hlt, if_true]
      refine ih _ _ _ _ _ _ _ _ _ ?_ hn ?_ ?_ ?_ ?_ ?_
      · rw [hadd]; omega
      · rw [hadd]; omega
      · repeat' split
        all_goals simp [hb]
      · repeat' split
        all_goals simp [hf]
      · repeat' split
        all_goals simp [hp]
      · repeat' split
        all_goals simp [hr]
    · simp only [Bool.not_eq_true] at hlt
      simp [hlt, insert_leaves.while_0.after, hb, hf, hp, hr]

theorem insert_leaves_same (p : Mutation (Pool t)) (leaves : List (BoundedNat (2^256)))
    (encs : List (List (BoundedNat (2^8)))) (world : World)
    (hv : BoundedNat.eq p.val.version (2 : BoundedNat (2^16)) = true)
    (hn : (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val % 2 = 0) :
    Same t p.val (insert_leaves t p leaves encs world).1.val := by
  unfold Same Held Booked insert_leaves
  simp only [hv, if_true]
  have h := insert_loop_same t _ _ _ _ _ p (0 : BoundedNat (2^64)) (tree_no t p.val world).2
    (_root_.Object.id (Pool t) p.val) (_root_.MoveVector.length (BoundedNat (2^256)) leaves)
    ((tree_no t p.val world).1 <<< (32 : BoundedNat (2^8))) leaves encs world (Nat.le_refl _) hn rfl rfl rfl rfl rfl
  exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩

theorem allow_room_same (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (cap : PoolAdminCap)
    (p : Mutation (Pool t)) : Same t p.val (allow_room t w cap p).val := by
  unfold Same Held Booked allow_room
  simp only []
  split <;> simp

theorem deny_room_same (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (cap : PoolAdminCap)
    (p : Mutation (Pool t)) : Same t p.val (deny_room t w cap p).val := by
  unfold Same Held Booked deny_room
  simp only []
  split <;> simp

theorem migrate_same (cap : PoolAdminCap) (p : Mutation (Pool t)) (h : migrate.aborts t cap p = .NoAbort) :
    Same t p.val (migrate t cap p).val := by
  unfold migrate.aborts at h
  obtain ⟨hc, _⟩ := ar_if h
  unfold Same Held Booked migrate
  simp [hc]

theorem set_mode_same (cap : PoolAdminCap) (p : Mutation (Pool t)) (mode : BoundedNat (2^8))
    (h : set_mode.aborts t cap p mode = .NoAbort) : Same t p.val (set_mode t cap p mode).val := by
  unfold set_mode.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hc, _⟩ := ar_if h
  unfold Same Held Booked set_mode
  simp [hc]

theorem set_faucet_grant_same (cap : PoolAdminCap) (p : Mutation (Pool t)) (value : BoundedNat (2^64))
    (world : World) (h : set_faucet_grant.aborts t cap p value world = .NoAbort) :
    Same t p.val (set_faucet_grant t cap p value world).1.val := by
  unfold set_faucet_grant.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hc, _⟩ := ar_if h
  unfold Same Held Booked set_faucet_grant
  simp only [hc, ↓reduceIte]
  repeat' split
  all_goals simp

theorem set_edge_fee_cfg_same (cap : PoolAdminCap) (p : Mutation (Pool t))
    (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t) (world : World)
    (h : set_edge_fee_cfg.aborts t cap p cfg world = .NoAbort) :
    Same t p.val (set_edge_fee_cfg t cap p cfg world).1.val := by
  unfold set_edge_fee_cfg.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hc, _⟩ := ar_if h
  unfold Same Held Booked set_edge_fee_cfg
  simp only [hc, ↓reduceIte]
  repeat' split
  all_goals simp

theorem pin_caps_vk_same (p : Mutation (Pool t)) (vk : _root_.essey_v4_pool.Pool_vk.VerifyingKey) (world : World) :
    Same t p.val (pin_caps_vk t p vk world).1.val := by
  unfold Same Held Booked pin_caps_vk
  rcases hc : caps_pinned t p.val world with ⟨b, w1⟩
  cases b <;> simp

theorem pin_vk_same (cap : PoolAdminCap) (p : Mutation (Pool t)) (vk : _root_.essey_v4_pool.Pool_vk.VerifyingKey)
    (world : World) (h : pin_vk.aborts t cap p vk world = .NoAbort) :
    Same t p.val (pin_vk t cap p vk world).1.val := by
  unfold pin_vk.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hk, _⟩ := ar_if h
  have hc := pin_caps_vk_same t p vk world
  unfold Same Held Booked at hc ⊢
  unfold pin_vk
  simp only [hk, ↓reduceIte]
  repeat' split
  all_goals simp [hc]

/-- `keep_roots` writes dynamic fields under the pool's id and none of the four fields. -/
theorem keep_roots_loop_same (bal fau : _root_.Balance.Balance t) (rp : BoundedNat (2^64))
    (rr : _root_.Table.Table _root_.Object.ID (BoundedNat (2^64))) : ∀ (k : Nat)
    (p : Mutation (Pool t)) (i : BoundedNat (2^64)) (w : World) (roots : List (BoundedNat (2^256))) (w0 : World),
    (_root_.MoveVector.length (BoundedNat (2^256)) roots).val - i.val ≤ k → p.val.balance = bal →
    p.val.faucet = fau → p.val.reserved_pairs = rp → p.val.room_reserved = rr →
    (keep_roots.while_0 t p i w roots w0).1.val.balance = bal ∧
    (keep_roots.while_0 t p i w roots w0).1.val.faucet = fau ∧
    (keep_roots.while_0 t p i w roots w0).1.val.reserved_pairs = rp ∧
    (keep_roots.while_0 t p i w roots w0).1.val.room_reserved = rr := by
  intro k
  induction k with
  | zero =>
    intro p i w roots w0 hk hb hf hp hr
    have hlt : BoundedNat.lt i (_root_.MoveVector.length (BoundedNat (2^256)) roots) = false := by
      unfold BoundedNat.lt
      cases h : Nat.blt i.val (_root_.MoveVector.length (BoundedNat (2^256)) roots).val
      · rfl
      · rw [Nat.blt_eq] at h; omega
    rw [keep_roots.while_0.eq_1]
    simp [hlt, keep_roots.while_0.after, hb, hf, hp, hr]
  | succ k ih =>
    intro p i w roots w0 hk hb hf hp hr
    rw [keep_roots.while_0.eq_1]
    by_cases hlt : BoundedNat.lt i (_root_.MoveVector.length (BoundedNat (2^256)) roots) = true
    · have hiv : i.val < (_root_.MoveVector.length (BoundedNat (2^256)) roots).val := by
        simpa [BoundedNat.lt] using hlt
      have hbd := (_root_.MoveVector.length (BoundedNat (2^256)) roots).property
      have hadd : (BoundedNat.add i (1 : BoundedNat (2^64))).val = i.val + 1 := by
        have h1 : (1 : BoundedNat (2^64)).val = 1 := rfl
        simp only [BoundedNat.add, h1]
        simp only [show (2:Nat)^64 > 0 by decide, dite_true]
        exact Nat.mod_eq_of_lt (by omega)
      simp only [hlt, if_true]
      refine ih _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
      · rw [hadd]; omega
      · repeat' split
        all_goals simp [hb]
      · repeat' split
        all_goals simp [hf]
      · repeat' split
        all_goals simp [hp]
      · repeat' split
        all_goals simp [hr]
    · simp only [Bool.not_eq_true] at hlt
      simp [hlt, keep_roots.while_0.after, hb, hf, hp, hr]

theorem roll_tree_same (p : Mutation (Pool t)) (world : World) (h : roll_tree.aborts t p world = .NoAbort) :
    Same t p.val (roll_tree t p world).1.val := by
  unfold roll_tree.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, _⟩ := ar_if h
  have hk := fun (q : Mutation (Pool t)) (tree : _root_.essey_v4_pool.Merkle_tree.Tree) (w : World) =>
    keep_roots_loop_same t _ _ _ _ _ q (0 : BoundedNat (2^64)) w (_root_.essey_v4_pool.Merkle_tree.roots tree) w
      (Nat.le_refl _) rfl rfl rfl rfl
  unfold Same Held Booked roll_tree
  simp only [room_for_world, hroom, ↓reduceIte]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · repeat' split
    all_goals simp [keep_roots, (hk _ _ _).1]
  · repeat' split
    all_goals simp [keep_roots, (hk _ _ _).2.1]
  · repeat' split
    all_goals simp [keep_roots, (hk _ _ _).2.2.1]
  · repeat' split
    all_goals simp [keep_roots, (hk _ _ _).2.2.2]

theorem credit_reserved_held (p : Mutation (Pool t)) (room : _root_.Object.ID) (pairs : BoundedNat (2^64)) :
    Held t p.val (credit_reserved t p room pairs).val := by
  unfold Held credit_reserved
  simp only []
  split <;> simp

theorem debit_reserved_held (p : Mutation (Pool t)) (room : _root_.Object.ID) (pairs : BoundedNat (2^64)) :
    Held t p.val (debit_reserved t p room pairs).val := by
  unfold Held debit_reserved
  by_cases hz : BoundedNat.eq pairs (0 : BoundedNat (2^64)) = true <;> simp [hz]

theorem pay_booked (p : Mutation (Pool t)) (amount : BoundedNat (2^64)) (to : Address)
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address) (ge : Bool)
    (h : pay.aborts t p amount to ctx world ga ge = .NoAbort) :
    Booked t p.val (pay t p amount to ctx world ga ge).1.val := by
  unfold Booked
  cases h0 : BoundedNat.eq amount (0 : BoundedNat (2^64))
  · have hge : BoundedNat.ge (_root_.Balance.value t p.val.balance) amount = true := by
      unfold pay.aborts at h
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      exact (ar_if h).1
    have hge' : BoundedNat.ge p.val.balance.value amount = true := by
      simpa [_root_.Balance.value] using hge
    unfold pay
    simp [h0, hge', _root_.Balance.split, _root_.Balance.value, _root_.Transfer.public_transfer]
  · unfold pay
    simp [h0]

theorem len_four_even (outs : List (BoundedNat (2^256)))
    (h : BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^256)) outs) (4 : BoundedNat (2^64)) = true) :
    (_root_.MoveVector.length (BoundedNat (2^256)) outs).val % 2 = 0 := by
  have hv : (_root_.MoveVector.length (BoundedNat (2^256)) outs).val = (4 : BoundedNat (2^64)).val := by
    simpa [BoundedNat.eq] using h
  have h4 : (4 : BoundedNat (2^64)).val = 4 := rfl
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem joinsplit_booked (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer_fee : BoundedNat (2^64))
    (recipient relayer : Address) (public_amount : BoundedNat (2^256)) (encs : List (List (BoundedNat (2^8))))
    (kind : BoundedNat (2^8)) (clock : _root_.Clock.Clock) (world : World)
    (h : joinsplit.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient
      relayer public_amount encs kind clock world = .NoAbort) :
    Booked t p.val (joinsplit t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient
      relayer public_amount encs kind clock world).1.val := by
  obtain ⟨_, _, hfee, hrel, hlen, hroom, _, _, hv, _⟩ := joinsplit_noabort t p cfg proof root n0 n1 outs eph_x
    eph_y fee_ct fee_commit relayer_fee recipient relayer public_amount encs kind clock world h
  have hev := len_four_even outs hlen
  unfold joinsplit
  simp only [hfee, hrel, hlen, hroom, ↓reduceIte]
  have hm := mark_spent_same t p root n0 n1
  have hi := fun w w' => insert_leaves_same t (mark_spent t p root n0 n1 w).1 outs encs w'
    (by rw [mark_spent_version]; exact hv) hev
  exact (same_trans t (hm _) (hi _ _)).2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem joinsplit2_booked (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64))
    (encs : List (List (BoundedNat (2^8)))) (now_s : BoundedNat (2^64)) (cap_ct : List (BoundedNat (2^256)))
    (clock : _root_.Clock.Clock) (world : World)
    (h : joinsplit2.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      now_s cap_ct clock world = .NoAbort) :
    Booked t p.val (joinsplit2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      now_s cap_ct clock world).1.val := by
  obtain ⟨_, hfee, hrel, hlen, hcap, _, _, _, hroom, _, _, _, hv, _⟩ := joinsplit2_noabort t p cfg proof root n0 n1
    outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct clock world h
  have hev := len_four_even outs hlen
  unfold joinsplit2
  simp only [hfee, hrel, hlen, hcap, hroom, ↓reduceIte, room_for_world, check_spend_world, accept_fee_world,
    ext_hash_world, verify_world]
  have hm := mark_spent_same t p root n0 n1 world
  have hi := fun w => insert_leaves_same t (mark_spent t p root n0 n1 world).1 outs encs w
    (by rw [mark_spent_version]; exact hv) hev
  exact (same_trans t hm (hi _)).2

theorem pair_even (i : Nat) (a b : BoundedNat (2^256)) :
    (_root_.MoveVector.length (BoundedNat (2^256))
      (_root_.MoveVector.push_back (BoundedNat (2^256))
        (_root_.MoveVector.push_back (BoundedNat (2^256))
          (@Prover.Mutation.Mutation.ofLocal AnyKey _ i (_root_.MoveVector.empty (BoundedNat (2^256)))).val a)
        b)).val % 2 = 0 := by
  simp [_root_.MoveVector.length, _root_.MoveVector.push_back, _root_.MoveVector.empty]

/-- Coin one call moves, by bucket and direction, in units of the pool's coin type. -/
structure Flow where
  /-- `deposit`: the coin joined to `balance`. -/
  deposited : Nat
  /-- `faucet_grant`: moved from `faucet` to `balance`. -/
  granted : Nat
  /-- `fund_faucet`: the coin joined to `faucet`. -/
  funded : Nat
  /-- `withdraw`: paid from `balance` to the recipient. -/
  withdrawn : Nat
  /-- Relayer fee paid from `balance`: `transfer`, `transfer2`, `withdraw`, `room_pay_relayer`. -/
  relayerPaid : Nat
  /-- `take_faucet`: the whole `faucet` reserve, returned to the admin caller. -/
  faucetTaken : Nat

def Flow.quiet : Flow := ⟨0, 0, 0, 0, 0, 0⟩

/-- `b` is `a` after the flow `f`, bucket by bucket. Stated with additions only, so nothing truncates. -/
def Settles (a : Pool t) (f : Flow) (b : Pool t) : Prop :=
  b.balance.value.val + f.withdrawn + f.relayerPaid = a.balance.value.val + f.deposited + f.granted ∧
  b.faucet.value.val + f.granted + f.faucetTaken = a.faucet.value.val + f.funded

omit [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t] in
theorem settles_of {a b : Pool t} {d g fu wd r tk : Nat}
    (hb : b.balance.value.val + wd + r = a.balance.value.val + d + g)
    (hf : b.faucet.value.val + g + tk = a.faucet.value.val + fu) : Settles t a ⟨d, g, fu, wd, r, tk⟩ b :=
  ⟨hb, hf⟩

omit [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t] in
theorem settles_quiet {a b : Pool t} (h : Held t a b) : Settles t a Flow.quiet b := by
  obtain ⟨hb, hf⟩ := h
  exact settles_of t (by rw [hb]) (by rw [hf])

theorem fund_faucet_ledger (cap : PoolAdminCap) (p : Mutation (Pool t)) (c : _root_.Coin.Coin t) (world : World)
    (h : fund_faucet.aborts t cap p c world = .NoAbort) :
    Settles t p.val ⟨0, 0, c.balance.value.val, 0, 0, 0⟩ (fund_faucet t cap p c world).1.val ∧
    Booked t p.val (fund_faucet t cap p c world).1.val := by
  unfold fund_faucet.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, (hjoin : _root_.Balance.join.aborts t _ _ = .NoAbort)⟩ :=
    ar_bind (e := _root_.Coin.into_balance.aborts t c world) h
  unfold _root_.Balance.join.aborts at hjoin
  have hadd := (bn_add_aborts_eq_false_iff _ _).mp (ar_unless hjoin).1
  have hsum : p.val.faucet.value.val + c.balance.value.val < 2^64 := by
    simpa [_root_.Coin.into_balance] using hadd
  have hb : (fund_faucet t cap p c world).1.val.balance = p.val.balance := by
    unfold fund_faucet
    simp
  have hf : (fund_faucet t cap p c world).1.val.faucet.value.val =
      p.val.faucet.value.val + c.balance.value.val := by
    unfold fund_faucet
    simp [_root_.Balance.join, _root_.Coin.into_balance]
    exact bn_add_val_of_lt _ _ hsum
  refine ⟨settles_of t (by rw [hb]) (by omega), ?_⟩
  unfold Booked fund_faucet
  simp

theorem take_faucet_ledger (cap : PoolAdminCap) (p : Mutation (Pool t))
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World)
    (h : take_faucet.aborts t cap p ctx world = .NoAbort) :
    Settles t p.val ⟨0, 0, 0, 0, 0, p.val.faucet.value.val⟩ (take_faucet t cap p ctx world).2.1.val ∧
    Booked t p.val (take_faucet t cap p ctx world).2.1.val := by
  unfold take_faucet.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hc, _⟩ := ar_if h
  have hge : BoundedNat.ge p.val.faucet.value p.val.faucet.value = true :=
    (bn_ge_iff _ _).mpr (Nat.le_refl _)
  have hb : (take_faucet t cap p ctx world).2.1.val.balance = p.val.balance := by
    unfold take_faucet
    simp [hc, _root_.Balance.withdraw_all, _root_.Balance.split, hge]
  have hf : (take_faucet t cap p ctx world).2.1.val.faucet.value.val = 0 := by
    unfold take_faucet
    simp [hc, _root_.Balance.withdraw_all, _root_.Balance.split, hge, BoundedNat.sub]
  refine ⟨settles_of t (by rw [hb]) (by omega), ?_⟩
  unfold Booked take_faucet
  simp [hc, _root_.Balance.withdraw_all, _root_.Balance.split, hge]

theorem deposit_ledger (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (coin : _root_.Coin.Coin t) (proof : List (BoundedNat (2^8)))
    (note fee_note eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (enc_note enc_fee : List (BoundedNat (2^8)))
    (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext) (world : World)
    (h : deposit.aborts t p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx
      world = .NoAbort) :
    Settles t p.val ⟨coin.balance.value.val, 0, 0, 0, 0, 0⟩
      (deposit t p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx
        world).1.val ∧
    Booked t p.val
      (deposit t p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx
        world).1.val := by
  obtain ⟨_, _, hroom, _, hsum, hv, _⟩ := deposit_noabort t p cfg coin proof note fee_note eph_x eph_y fee_ct
    fee_commit enc_note enc_fee clock ctx world h
  have hs := fun (q : Mutation (Pool t)) (hq : BoundedNat.eq q.val.version (2 : BoundedNat (2^16)) = true)
      (i : Nat) (e : List (List (BoundedNat (2^8)))) (w : World) =>
    insert_leaves_same t q _ e w hq (pair_even i note fee_note)
  unfold Settles Booked deposit
  simp only [assert_denom_world, room_for_world, hroom, ↓reduceIte]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [(insert_leaves_money t _ _ _ _ ?_ (len_pair _ _ _)).1]
    · simp [_root_.Balance.join, _root_.Coin.into_balance]
      exact bn_add_val_of_lt _ _ hsum
    · simpa using hv
  · rw [(insert_leaves_money t _ _ _ _ ?_ (len_pair _ _ _)).2.1]
    · simp
    · simpa using hv
  · rw [(hs _ ?_ _ _ _).2.1]
    · simp
    · simpa using hv
  · rw [(hs _ ?_ _ _ _).2.2]
    · simp
    · simpa using hv

theorem faucet_grant_ledger (p : Mutation (Pool t)) (cap : FaucetCap)
    (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t) (proof : List (BoundedNat (2^8)))
    (note fee_note eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (enc_note enc_fee : List (BoundedNat (2^8)))
    (clock : _root_.Clock.Clock) (world : World)
    (h : faucet_grant.aborts t p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
      world = .NoAbort) :
    Settles t p.val ⟨0, (faucet_grant_value t p.val world).1.val, 0, 0, 0, 0⟩
      (faucet_grant t p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
        world).1.val ∧
    Booked t p.val
      (faucet_grant t p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
        world).1.val := by
  obtain ⟨_, hge, hroom, _, hsum, hv, _⟩ := faucet_grant_noabort t p cap cfg proof note fee_note eph_x eph_y
    fee_ct fee_commit enc_note enc_fee clock world h
  have hge' : BoundedNat.ge p.val.faucet.value (faucet_grant_value t p.val world).1 = true := by
    simpa [_root_.Balance.value] using hge
  have hle := (bn_ge_iff _ _).mp hge'
  have hs := fun (q : Mutation (Pool t)) (hq : BoundedNat.eq q.val.version (2 : BoundedNat (2^16)) = true)
      (i : Nat) (e : List (List (BoundedNat (2^8)))) (w : World) =>
    insert_leaves_same t q _ e w hq (pair_even i note fee_note)
  unfold Settles Booked faucet_grant
  simp only [faucet_grant_value_world, room_for_world, hge, hroom, ↓reduceIte]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [(insert_leaves_money t _ _ _ _ ?_ (len_pair _ _ _)).1]
    · simp [_root_.Balance.join, _root_.Balance.split, hge']
      exact bn_add_val_of_lt _ _ hsum
    · simpa using hv
  · rw [(insert_leaves_money t _ _ _ _ ?_ (len_pair _ _ _)).2.1]
    · simp [_root_.Balance.split, hge', BoundedNat.sub]
      omega
    · simpa using hv
  · rw [(hs _ ?_ _ _ _).2.1]
    · simp
    · simpa using hv
  · rw [(hs _ ?_ _ _ _).2.2]
    · simp
    · simpa using hv

theorem transfer_ledger (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64))
    (encs : List (List (BoundedNat (2^8)))) (clock : _root_.Clock.Clock)
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address) (ge : Bool)
    (h : transfer.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      clock ctx world ga ge = .NoAbort) :
    Settles t p.val ⟨0, 0, 0, 0, relayer_fee.val, 0⟩
      (transfer t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs clock ctx
        world ga ge).1.val ∧
    Booked t p.val
      (transfer t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs clock ctx
        world ga ge).1.val := by
  obtain ⟨hjs, hp⟩ := transfer_noabort t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer
    relayer_fee encs clock ctx world ga ge h
  obtain ⟨hjb, hjf⟩ := joinsplit_money t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee _
    relayer _ encs _ clock world hjs
  have hjk := joinsplit_booked t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee _
    relayer _ encs _ clock world hjs
  obtain ⟨hpb, hpf, _, _⟩ := pay_money t _ _ _ _ _ _ _ hp
  have hpk := pay_booked t _ _ _ _ _ _ _ hp
  rw [hjb] at hpb
  unfold transfer
  exact ⟨settles_of t (by omega) (by rw [hpf, hjf]), ⟨hpk.1.trans hjk.1, hpk.2.trans hjk.2⟩⟩

theorem transfer2_ledger (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64))
    (encs : List (List (BoundedNat (2^8)))) (now_s : BoundedNat (2^64)) (cap_ct : List (BoundedNat (2^256)))
    (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address)
    (ge : Bool)
    (h : transfer2.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      now_s cap_ct clock ctx world ga ge = .NoAbort) :
    Settles t p.val ⟨0, 0, 0, 0, relayer_fee.val, 0⟩
      (transfer2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct
        clock ctx world ga ge).1.val ∧
    Booked t p.val
      (transfer2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct
        clock ctx world ga ge).1.val := by
  obtain ⟨hjs, hp⟩ := transfer2_noabort t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer
    relayer_fee encs now_s cap_ct clock ctx world ga ge h
  obtain ⟨hjb, hjf, _, _⟩ := joinsplit2_frame t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer
    relayer_fee encs now_s cap_ct clock world hjs
  have hjk := joinsplit2_booked t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer
    relayer_fee encs now_s cap_ct clock world hjs
  obtain ⟨hpb, hpf, _, _⟩ := pay_money t _ _ _ _ _ _ _ hp
  have hpk := pay_booked t _ _ _ _ _ _ _ hp
  rw [hjb] at hpb
  unfold transfer2
  exact ⟨settles_of t (by omega) (by rw [hpf, hjf]), ⟨hpk.1.trans hjk.1, hpk.2.trans hjk.2⟩⟩

theorem withdraw_ledger (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (amount : BoundedNat (2^64))
    (recipient relayer : Address) (relayer_fee : BoundedNat (2^64)) (encs : List (List (BoundedNat (2^8))))
    (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address)
    (ge : Bool)
    (h : withdraw.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer
      relayer_fee encs clock ctx world ga ge = .NoAbort) :
    Settles t p.val ⟨0, 0, 0, amount.val, relayer_fee.val, 0⟩
      (withdraw t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer relayer_fee
        encs clock ctx world ga ge).1.val ∧
    Booked t p.val
      (withdraw t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer relayer_fee
        encs clock ctx world ga ge).1.val := by
  obtain ⟨_, hge1, hge2, hjs, hp1, hp2⟩ := withdraw_noabort t p cfg proof root n0 n1 outs eph_x eph_y fee_ct
    fee_commit amount recipient relayer relayer_fee encs clock ctx world ga ge h
  obtain ⟨hjb, hjf⟩ := joinsplit_money t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee
    recipient relayer _ encs _ clock world hjs
  have hjk := joinsplit_booked t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee
    recipient relayer _ encs _ clock world hjs
  obtain ⟨hb1, hf1, _, _⟩ := pay_money t _ _ _ _ _ _ _ hp1
  have hk1 := pay_booked t _ _ _ _ _ _ _ hp1
  obtain ⟨hb2, hf2, _, _⟩ := pay_money t _ _ _ _ _ _ _ hp2
  have hk2 := pay_booked t _ _ _ _ _ _ _ hp2
  rw [hjb] at hb1
  have kb := (fun (x y z r am : Nat) (h2 : x + r = y) (h1 : y + am = z) => (by omega : x + am + r = z + 0 + 0))
    _ _ _ _ _ hb2 hb1
  have kf := congrArg (fun x : _root_.Balance.Balance t => x.value.val) (hf2.trans (hf1.trans hjf))
  unfold withdraw
  simp only [assert_denom_world, hge1, hge2, ↓reduceIte]
  exact ⟨settles_of t kb kf, ⟨hk2.1.trans (hk1.1.trans hjk.1), hk2.2.trans (hk1.2.trans hjk.2)⟩⟩

theorem room_pay_relayer_ledger (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (fee : BoundedNat (2^64))
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address) (ge : Bool)
    (h : room_pay_relayer.aborts t w p x fee ctx world ga ge = .NoAbort) :
    Settles t p.val ⟨0, 0, 0, 0, fee.val, 0⟩ (room_pay_relayer t w p x fee ctx world ga ge).1.val ∧
    Booked t p.val (room_pay_relayer t w p x fee ctx world ga ge).1.val := by
  unfold room_pay_relayer.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hfee, hp⟩ := ar_if h
  obtain ⟨hpb, hpf, _, _⟩ := pay_money t _ _ _ _ _ _ _ hp
  have hpk := pay_booked t _ _ _ _ _ _ _ hp
  unfold room_pay_relayer
  simp only [hfee, ↓reduceIte]
  exact ⟨settles_of t (by omega) (by rw [hpf]), hpk⟩

theorem room_spend_same (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (root n0 n1 : BoundedNat (2^256))
    (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (world : World)
    (h : room_spend.aborts t w p x root n0 n1 leaves encs world = .NoAbort) :
    Same t p.val (room_spend t w p x root n0 n1 leaves encs world).1.val := by
  unfold room_spend.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hlo, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  obtain ⟨_, hil⟩ := ar_bind h
  have hv := insert_leaves_version t _ _ _ _ hil
  unfold room_spend
  simp only [room_for_world, hroom, ↓reduceIte]
  exact same_trans t (mark_spent_same t p root n0 n1 _)
    (insert_leaves_same t _ leaves encs _ hv (leaves_ok_even leaves encs hlo))

theorem room_apply_same (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (root : BoundedNat (2^256))
    (nulls leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (world : World)
    (h : room_apply.aborts t w p x root nulls leaves encs world = .NoAbort) :
    Same t p.val (room_apply t w p x root nulls leaves encs world).1.val := by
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
  have hv := insert_leaves_version t _ _ _ _ hil
  unfold room_apply
  simp only [hn2, hl4, room_for_world, hroom, ↓reduceIte]
  exact same_trans t (mark_spent_same t p root _ _ _)
    (insert_leaves_same t _ leaves encs _ hv (leaves_ok_even leaves encs hlo))

omit [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t] in
theorem held_trans {a b c : Pool t} (h1 : Held t a b) (h2 : Held t b c) : Held t a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem room_lock_spend_held (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (root n0 n1 change fee_note : BoundedNat (2^256)) (enc_change enc_fee : List (BoundedNat (2^8)))
    (world : World)
    (h : room_lock_spend.aborts t w p x room root n0 n1 change fee_note enc_change enc_fee world = .NoAbort) :
    Held t p.val (room_lock_spend t w p x room root n0 n1 change fee_note enc_change enc_fee world).1.val := by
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
  have hv := insert_leaves_version t _ _ _ _ hil
  unfold room_lock_spend
  simp only [room_for_world, hroom, ↓reduceIte]
  exact held_trans t (same_trans t (mark_spent_same t p root n0 n1 _)
    (insert_leaves_same t _ _ _ _ hv (leaves_ok_even _ _ hlo))).1 (credit_reserved_held t _ _ _)

theorem room_insert_held (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (from_reserved : BoundedNat (2^64))
    (world : World) (h : room_insert.aborts t w p x room leaves encs from_reserved world = .NoAbort) :
    Held t p.val (room_insert t w p x room leaves encs from_reserved world).1.val := by
  unfold room_insert.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hlo, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hres, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  obtain ⟨hil, _⟩ := ar_bind h
  have hv := insert_leaves_version t _ _ _ _ hil
  unfold room_insert
  simp only [hres, room_for_world, hroom, ↓reduceIte]
  exact held_trans t (insert_leaves_same t _ leaves encs _ hv (leaves_ok_even leaves encs hlo)).1
    (debit_reserved_held t _ _ _)

theorem room_heartbeat_held (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (world : World)
    (h : room_heartbeat.aborts t w p x room leaves encs world = .NoAbort) :
    Held t p.val (room_heartbeat t w p x room leaves encs world).1.val := by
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
  have hv := insert_leaves_version t _ _ _ _ hil
  unfold room_heartbeat
  simp only [hl2, hge, room_for_world, hroom, ↓reduceIte]
  exact held_trans t (debit_reserved_held t _ _ _) (held_trans t
    (insert_leaves_same t _ leaves encs _ hv (leaves_ok_even leaves encs hlo)).1 (credit_reserved_held t _ _ _))

theorem room_reserve_held (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (pairs : BoundedNat (2^64)) (world : World) (h : room_reserve.aborts t w p x room pairs world = .NoAbort) :
    Held t p.val (room_reserve t w p x room pairs world).1.val := by
  unfold room_reserve.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  have hroom : (room_for t p.val (BoundedNat.add ((BoundedNat.convert p.val.reserved_pairs) : BoundedU128)
      ((BoundedNat.convert pairs) : BoundedU128)) (0 : BoundedNat (2^128)) true world).1 = true := (ar_if h).1
  unfold room_reserve
  simp only [room_for_world, hroom, ↓reduceIte]
  exact credit_reserved_held t _ _ _

theorem room_release_held (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (pairs : BoundedNat (2^64)) (h : room_release.aborts t w p x room pairs = .NoAbort) :
    Held t p.val (room_release t w p x room pairs).val := by
  unfold room_release.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hge, _⟩ := ar_if h
  have hd := debit_reserved_held t p room pairs
  unfold Held at hd ⊢
  unfold room_release
  simp only [hge, ↓reduceIte]
  by_cases hz : BoundedNat.eq pairs (0 : BoundedNat (2^64)) = true <;> simp [hz, hd]

/-- `Step` with the coin each call moves: `Moved a f b` holds when a function of `pool.move` that takes `&mut Pool`
returns, taking a pool with value `a` to one with value `b`, and `f` is that function's flow. One constructor per
constructor of `Step`, same arguments (`step_moved`, `moved_step`). -/
inductive Moved : Pool t → Flow → World → Pool t → World → Prop
  | allow_room (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (cap : PoolAdminCap)
      (p : Mutation (Pool t)) (world : World)
      (h : allow_room.aborts t w cap p = .NoAbort) :
      Moved p.val Flow.quiet world (allow_room t w cap p).val world
  | deny_room (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (cap : PoolAdminCap)
      (p : Mutation (Pool t)) (world : World)
      (h : deny_room.aborts t w cap p = .NoAbort) :
      Moved p.val Flow.quiet world (deny_room t w cap p).val world
  | migrate (cap : PoolAdminCap) (p : Mutation (Pool t)) (world : World)
      (h : migrate.aborts t cap p = .NoAbort) :
      Moved p.val Flow.quiet world (migrate t cap p).val world
  | set_faucet_grant (cap : PoolAdminCap) (p : Mutation (Pool t)) (value : BoundedNat (2^64)) (world : World)
      (h : set_faucet_grant.aborts t cap p value world = .NoAbort) :
      Moved p.val Flow.quiet world (set_faucet_grant t cap p value world).1.val (set_faucet_grant t cap p value world).2
  | set_edge_fee_cfg (cap : PoolAdminCap) (p : Mutation (Pool t))
      (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
      (world : World)
      (h : set_edge_fee_cfg.aborts t cap p cfg world = .NoAbort) :
      Moved p.val Flow.quiet world (set_edge_fee_cfg t cap p cfg world).1.val (set_edge_fee_cfg t cap p cfg world).2
  | set_mode (cap : PoolAdminCap) (p : Mutation (Pool t)) (world : World) (mode : BoundedNat (2^8))
      (h : set_mode.aborts t cap p mode = .NoAbort) :
      Moved p.val Flow.quiet world (set_mode t cap p mode).val world
  | fund_faucet (cap : PoolAdminCap) (p : Mutation (Pool t)) (c : _root_.Coin.Coin t) (world : World)
      (h : fund_faucet.aborts t cap p c world = .NoAbort) :
      Moved p.val ⟨0, 0, c.balance.value.val, 0, 0, 0⟩ world (fund_faucet t cap p c world).1.val (fund_faucet t cap p c world).2
  | take_faucet (cap : PoolAdminCap) (p : Mutation (Pool t)) (ctx : Mutation _root_.Tx_context.TxContext)
      (world : World)
      (h : take_faucet.aborts t cap p ctx world = .NoAbort) :
      Moved p.val ⟨0, 0, 0, 0, 0, p.val.faucet.value.val⟩ world (take_faucet t cap p ctx world).2.1.val (take_faucet t cap p ctx world).2.2.2
  | pin_vk (cap : PoolAdminCap) (p : Mutation (Pool t)) (vk : _root_.essey_v4_pool.Pool_vk.VerifyingKey)
      (world : World)
      (h : pin_vk.aborts t cap p vk world = .NoAbort) :
      Moved p.val Flow.quiet world (pin_vk t cap p vk world).1.val (pin_vk t cap p vk world).2
  | deposit (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t) (coin : _root_.Coin.Coin t)
      (proof : List (BoundedNat (2^8)))
      (note fee_note eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (enc_note enc_fee : List (BoundedNat (2^8)))
      (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext) (world : World)
      (h : deposit.aborts t p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx
          world = .NoAbort) :
      Moved p.val ⟨coin.balance.value.val, 0, 0, 0, 0, 0⟩ world
        (deposit t p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx
          world).1.val
        (deposit t p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx
          world).2.2
  | faucet_grant (p : Mutation (Pool t)) (cap : FaucetCap) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
      (proof : List (BoundedNat (2^8)))
      (note fee_note eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (enc_note enc_fee : List (BoundedNat (2^8)))
      (clock : _root_.Clock.Clock) (world : World)
      (h : faucet_grant.aborts t p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
          world = .NoAbort) :
      Moved p.val ⟨0, (faucet_grant_value t p.val world).1.val, 0, 0, 0, 0⟩ world
        (faucet_grant t p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
          world).1.val
        (faucet_grant t p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
          world).2
  | transfer (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
      (proof : List (BoundedNat (2^8)))
      (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
        (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256))
      (relayer : Address) (relayer_fee : BoundedNat (2^64)) (encs : List (List (BoundedNat (2^8))))
        (clock : _root_.Clock.Clock)
      (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address) (ge : Bool)
      (h : transfer.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs clock
          ctx world ga ge = .NoAbort) :
      Moved p.val ⟨0, 0, 0, 0, relayer_fee.val, 0⟩ world
        (transfer t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs clock ctx
          world ga ge).1.val
        (transfer t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs clock ctx
          world ga ge).2.2.1
  | transfer2 (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
      (proof : List (BoundedNat (2^8)))
      (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
        (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256))
      (relayer : Address) (relayer_fee : BoundedNat (2^64)) (encs : List (List (BoundedNat (2^8))))
        (now_s : BoundedNat (2^64))
      (cap_ct : List (BoundedNat (2^256))) (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext)
      (world : World) (ga : Address) (ge : Bool)
      (h : transfer2.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
          now_s cap_ct clock ctx world ga ge = .NoAbort) :
      Moved p.val ⟨0, 0, 0, 0, relayer_fee.val, 0⟩ world
        (transfer2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct
          clock ctx world ga ge).1.val
        (transfer2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct
          clock ctx world ga ge).2.2.1
  | withdraw (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
      (proof : List (BoundedNat (2^8)))
      (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
        (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256))
      (amount : BoundedNat (2^64)) (recipient relayer : Address) (relayer_fee : BoundedNat (2^64))
      (encs : List (List (BoundedNat (2^8)))) (clock : _root_.Clock.Clock)
        (ctx : Mutation _root_.Tx_context.TxContext)
      (world : World) (ga : Address) (ge : Bool)
      (h : withdraw.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer
          relayer_fee encs clock ctx world ga ge = .NoAbort) :
      Moved p.val ⟨0, 0, 0, amount.val, relayer_fee.val, 0⟩ world
        (withdraw t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer relayer_fee
          encs clock ctx world ga ge).1.val
        (withdraw t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer relayer_fee
          encs clock ctx world ga ge).2.2.1
  | room_lock_spend (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (p : Mutation (Pool t)) (x : w)
      (room : _root_.Object.ID) (root n0 n1 change fee_note : BoundedNat (2^256))
      (enc_change enc_fee : List (BoundedNat (2^8))) (world : World)
      (h : room_lock_spend.aborts t w p x room root n0 n1 change fee_note enc_change enc_fee world = .NoAbort) :
      Moved p.val Flow.quiet world (room_lock_spend t w p x room root n0 n1 change fee_note enc_change enc_fee world).1.val
        (room_lock_spend t w p x room root n0 n1 change fee_note enc_change enc_fee world).2
  | room_spend (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (p : Mutation (Pool t)) (x : w)
      (root n0 n1 : BoundedNat (2^256)) (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8))))
        (world : World)
      (h : room_spend.aborts t w p x root n0 n1 leaves encs world = .NoAbort) :
      Moved p.val Flow.quiet world (room_spend t w p x root n0 n1 leaves encs world).1.val
        (room_spend t w p x root n0 n1 leaves encs world).2
  | room_apply (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (p : Mutation (Pool t)) (x : w)
      (root : BoundedNat (2^256)) (nulls : List (BoundedNat (2^256))) (leaves : List (BoundedNat (2^256)))
        (encs : List (List (BoundedNat (2^8)))) (world : World)
      (h : room_apply.aborts t w p x root nulls leaves encs world = .NoAbort) :
      Moved p.val Flow.quiet world (room_apply t w p x root nulls leaves encs world).1.val
        (room_apply t w p x root nulls leaves encs world).2
  | room_insert (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (p : Mutation (Pool t)) (x : w)
      (room : _root_.Object.ID) (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8))))
        (from_reserved : BoundedNat (2^64)) (world : World)
      (h : room_insert.aborts t w p x room leaves encs from_reserved world = .NoAbort) :
      Moved p.val Flow.quiet world (room_insert t w p x room leaves encs from_reserved world).1.val
        (room_insert t w p x room leaves encs from_reserved world).2
  | room_heartbeat (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (p : Mutation (Pool t)) (x : w)
      (room : _root_.Object.ID) (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8))))
        (world : World)
      (h : room_heartbeat.aborts t w p x room leaves encs world = .NoAbort) :
      Moved p.val Flow.quiet world (room_heartbeat t w p x room leaves encs world).1.val
        (room_heartbeat t w p x room leaves encs world).2
  | room_reserve (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (p : Mutation (Pool t)) (x : w)
      (room : _root_.Object.ID) (pairs : BoundedNat (2^64)) (world : World)
      (h : room_reserve.aborts t w p x room pairs world = .NoAbort) :
      Moved p.val Flow.quiet world (room_reserve t w p x room pairs world).1.val (room_reserve t w p x room pairs world).2
  | room_release (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (p : Mutation (Pool t))
      (world : World) (x : w) (room : _root_.Object.ID) (pairs : BoundedNat (2^64))
      (h : room_release.aborts t w p x room pairs = .NoAbort) :
      Moved p.val Flow.quiet world (room_release t w p x room pairs).val world
  | room_pay_relayer (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (p : Mutation (Pool t))
      (x : w)
      (fee : BoundedNat (2^64)) (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address)
        (ge : Bool)
      (h : room_pay_relayer.aborts t w p x fee ctx world ga ge = .NoAbort) :
      Moved p.val ⟨0, 0, 0, 0, fee.val, 0⟩ world (room_pay_relayer t w p x fee ctx world ga ge).1.val
        (room_pay_relayer t w p x fee ctx world ga ge).2.2.1
  | roll_tree (p : Mutation (Pool t)) (world : World)
      (h : roll_tree.aborts t p world = .NoAbort) :
      Moved p.val Flow.quiet world (roll_tree t p world).1.val (roll_tree t p world).2
/-- Every step has a flow. -/
theorem step_moved {a b : Pool t} {w w' : World} (h : Step t a w b w') : ∃ f, Moved t a f w b w' := by
  cases h
  · exact ⟨_, Moved.allow_room _ _ _ _ (by assumption)⟩
  · exact ⟨_, Moved.deny_room _ _ _ _ (by assumption)⟩
  · exact ⟨_, Moved.migrate _ _ _ (by assumption)⟩
  · exact ⟨_, Moved.set_faucet_grant _ _ _ _ (by assumption)⟩
  · exact ⟨_, Moved.set_edge_fee_cfg _ _ _ _ (by assumption)⟩
  · exact ⟨_, Moved.set_mode _ _ _ _ (by assumption)⟩
  · exact ⟨_, Moved.fund_faucet _ _ _ _ (by assumption)⟩
  · exact ⟨_, Moved.take_faucet _ _ _ _ (by assumption)⟩
  · exact ⟨_, Moved.pin_vk _ _ _ _ (by assumption)⟩
  · exact ⟨_, Moved.deposit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)⟩
  · exact ⟨_, Moved.faucet_grant _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)⟩
  · exact ⟨_, Moved.transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)⟩
  · exact ⟨_, Moved.transfer2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)⟩
  · exact ⟨_, Moved.withdraw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)⟩
  · exact ⟨_, Moved.room_lock_spend _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)⟩
  · exact ⟨_, Moved.room_spend _ _ _ _ _ _ _ _ _ (by assumption)⟩
  · exact ⟨_, Moved.room_apply _ _ _ _ _ _ _ _ (by assumption)⟩
  · exact ⟨_, Moved.room_insert _ _ _ _ _ _ _ _ (by assumption)⟩
  · exact ⟨_, Moved.room_heartbeat _ _ _ _ _ _ _ (by assumption)⟩
  · exact ⟨_, Moved.room_reserve _ _ _ _ _ _ (by assumption)⟩
  · exact ⟨_, Moved.room_release _ _ _ _ _ _ (by assumption)⟩
  · exact ⟨_, Moved.room_pay_relayer _ _ _ _ _ _ _ _ (by assumption)⟩
  · exact ⟨_, Moved.roll_tree _ _ (by assumption)⟩

/-- A flow is recorded only for a step. -/
theorem moved_step {a b : Pool t} {w w' : World} {f : Flow} (h : Moved t a f w b w') : Step t a w b w' := by
  cases h
  · exact Step.allow_room _ _ _ _ (by assumption)
  · exact Step.deny_room _ _ _ _ (by assumption)
  · exact Step.migrate _ _ _ (by assumption)
  · exact Step.set_faucet_grant _ _ _ _ (by assumption)
  · exact Step.set_edge_fee_cfg _ _ _ _ (by assumption)
  · exact Step.set_mode _ _ _ _ (by assumption)
  · exact Step.fund_faucet _ _ _ _ (by assumption)
  · exact Step.take_faucet _ _ _ _ (by assumption)
  · exact Step.pin_vk _ _ _ _ (by assumption)
  · exact Step.deposit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
  · exact Step.faucet_grant _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
  · exact Step.transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
  · exact Step.transfer2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
  · exact Step.withdraw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
  · exact Step.room_lock_spend _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
  · exact Step.room_spend _ _ _ _ _ _ _ _ _ (by assumption)
  · exact Step.room_apply _ _ _ _ _ _ _ _ (by assumption)
  · exact Step.room_insert _ _ _ _ _ _ _ _ (by assumption)
  · exact Step.room_heartbeat _ _ _ _ _ _ _ (by assumption)
  · exact Step.room_reserve _ _ _ _ _ _ (by assumption)
  · exact Step.room_release _ _ _ _ _ _ (by assumption)
  · exact Step.room_pay_relayer _ _ _ _ _ _ _ _ (by assumption)
  · exact Step.roll_tree _ _ (by assumption)

/-- One call: each bucket changes by exactly the call's flow. -/
theorem moved_settles {a b : Pool t} {w w' : World} {f : Flow} (h : Moved t a f w b w') : Settles t a f b := by
  cases h
  · exact settles_quiet t (allow_room_same t _ _ _).1
  · exact settles_quiet t (deny_room_same t _ _ _).1
  · exact settles_quiet t (migrate_same t _ _ (by assumption)).1
  · exact settles_quiet t (set_faucet_grant_same t _ _ _ _ (by assumption)).1
  · exact settles_quiet t (set_edge_fee_cfg_same t _ _ _ _ (by assumption)).1
  · exact settles_quiet t (set_mode_same t _ _ _ (by assumption)).1
  · exact (fund_faucet_ledger t _ _ _ _ (by assumption)).1
  · exact (take_faucet_ledger t _ _ _ _ (by assumption)).1
  · exact settles_quiet t (pin_vk_same t _ _ _ _ (by assumption)).1
  · exact (deposit_ledger t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)).1
  · exact (faucet_grant_ledger t _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)).1
  · exact (transfer_ledger t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)).1
  · exact (transfer2_ledger t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)).1
  · exact (withdraw_ledger t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)).1
  · exact settles_quiet t (room_lock_spend_held t _ _ _ _ _ _ _ _ _ _ _ _ (by assumption))
  · exact settles_quiet t (room_spend_same t _ _ _ _ _ _ _ _ _ (by assumption)).1
  · exact settles_quiet t (room_apply_same t _ _ _ _ _ _ _ _ (by assumption)).1
  · exact settles_quiet t (room_insert_held t _ _ _ _ _ _ _ _ (by assumption))
  · exact settles_quiet t (room_heartbeat_held t _ _ _ _ _ _ _ (by assumption))
  · exact settles_quiet t (room_reserve_held t _ _ _ _ _ _ (by assumption))
  · exact settles_quiet t (room_release_held t _ _ _ _ _ (by assumption))
  · exact (room_pay_relayer_ledger t _ _ _ _ _ _ _ _ (by assumption)).1
  · exact settles_quiet t (roll_tree_same t _ _ (by assumption)).1

/-- Any finite sequence of calls that return, with the flow of each, oldest first, and any change to the world
between them (`outside`, as in `Steps`). -/
inductive Trace : Pool t → World → List Flow → Pool t → World → Prop
  | refl (a : Pool t) (w : World) : Trace a w [] a w
  | tail {a b c : Pool t} {w w1 w2 : World} {fs : List Flow} {f : Flow} :
      Trace a w fs b w1 → Moved t b f w1 c w2 → Trace a w (fs ++ [f]) c w2
  | outside {a b : Pool t} {w w1 : World} {fs : List Flow} (w2 : World) : Trace a w fs b w1 → Trace a w fs b w2

/-- A trace is a sequence of steps, and every sequence of steps has a trace. -/
theorem trace_steps {a b : Pool t} {w w' : World} {fs : List Flow} (h : Trace t a w fs b w') : Steps t a w b w' := by
  induction h with
  | refl => exact Steps.refl _ _
  | tail _ hm ih => exact Steps.tail ih (moved_step t hm)
  | outside w2 _ ih => exact Steps.outside w2 ih

theorem steps_trace {a b : Pool t} {w w' : World} (h : Steps t a w b w') : ∃ fs, Trace t a w fs b w' := by
  induction h with
  | refl => exact ⟨[], Trace.refl _ _⟩
  | tail _ hs ih =>
    obtain ⟨fs, ht⟩ := ih
    obtain ⟨f, hm⟩ := step_moved t hs
    exact ⟨fs ++ [f], Trace.tail ht hm⟩
  | outside w2 _ ih =>
    obtain ⟨fs, ht⟩ := ih
    exact ⟨fs, Trace.outside w2 ht⟩

/-- The sum of one bucket of the flow over a trace. -/
def total (g : Flow → Nat) : List Flow → Nat
  | [] => 0
  | f :: fs => g f + total g fs

theorem total_snoc (g : Flow → Nat) (fs : List Flow) (f : Flow) : total g (fs ++ [f]) = total g fs + g f := by
  induction fs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [List.cons_append, total, ih]
    omega

/-- L1.6, coin conservation over call sequences. After any sequence of calls that return, `balance` is what it was
plus everything deposited and granted, less everything withdrawn and paid to relayers; `faucet` is what it was plus
everything funded, less everything granted and taken. Additions only, so no side truncates. -/
theorem conservation {a b : Pool t} {w w' : World} {fs : List Flow} (h : Trace t a w fs b w') :
    b.balance.value.val + total Flow.withdrawn fs + total Flow.relayerPaid fs =
      a.balance.value.val + total Flow.deposited fs + total Flow.granted fs ∧
    b.faucet.value.val + total Flow.granted fs + total Flow.faucetTaken fs =
      a.faucet.value.val + total Flow.funded fs := by
  induction h with
  | refl => simp [total]
  | tail _ hm ih =>
    obtain ⟨hb, hf⟩ := moved_settles t hm
    obtain ⟨ib, jf⟩ := ih
    simp only [total_snoc]
    omega
  | outside _ _ ih => exact ih

/-- `conservation` as differences over the integers: balance(b) − balance(a) = Σ inflow − Σ outflow. -/
theorem conservation_int {a b : Pool t} {w w' : World} {fs : List Flow} (h : Trace t a w fs b w') :
    (b.balance.value.val : Int) - a.balance.value.val =
      ((total Flow.deposited fs : Int) + total Flow.granted fs) -
        ((total Flow.withdrawn fs : Int) + total Flow.relayerPaid fs) ∧
    (b.faucet.value.val : Int) - a.faucet.value.val =
      (total Flow.funded fs : Int) - ((total Flow.granted fs : Int) + total Flow.faucetTaken fs) := by
  obtain ⟨hb, hf⟩ := conservation t h
  omega

/-- The two buckets together: coin enters the pool only by `deposit` and `fund_faucet`, and leaves it only by
`withdraw`, a relayer fee, and `take_faucet`. A grant moves coin between the buckets and cancels. -/
theorem conservation_whole {a b : Pool t} {w w' : World} {fs : List Flow} (h : Trace t a w fs b w') :
    b.balance.value.val + b.faucet.value.val + total Flow.withdrawn fs + total Flow.relayerPaid fs +
        total Flow.faucetTaken fs =
      a.balance.value.val + a.faucet.value.val + total Flow.deposited fs + total Flow.funded fs := by
  obtain ⟨hb, hf⟩ := conservation t h
  omega

end Proofs.PoolConserve
