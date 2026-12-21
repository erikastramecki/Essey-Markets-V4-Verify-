import essey_v4.Seal_policy
import Proofs.KeeperPoint
import Proofs.Bytes

/-! F6 and F7: exactly when the Seal policies of `seal_policy.move` return. A policy that returns is an approval:
the key servers dry-run it and release the key for `id` only when it does not abort. -/
namespace Proofs.Policy

open essey_v4.Seal_policy

abbrev AR := _root_.Abort.AbortResult _root_.Abort.AbortCode

/-- A call followed by the rest of the body does not abort exactly when neither does. -/
theorem ar_bind_iff {e rest : AR} :
    (match e with
      | .NoAbort => rest
      | .Aborted c => .Aborted c) = .NoAbort ↔ e = .NoAbort ∧ rest = .NoAbort := by
  cases e <;> simp

/-- An `assert!(c, code)` followed by the rest of the body does not abort exactly when `c` holds and the rest does
not abort. -/
theorem ar_if_iff {c : Prop} [Decidable c] {rest : AR} {code : _root_.Abort.AbortCode} :
    (if c then rest else .Aborted code) = .NoAbort ↔ c ∧ rest = .NoAbort := by
  by_cases h : c <;> simp [h]

/-- The generated obligations say "did not abort" as a match; this is the plain form. -/
theorem not_aborted {e : AR}
    (h : ¬ ((match e with
      | .NoAbort => false
      | .Aborted _ => true) = true)) : e = .NoAbort := by
  cases e <;> simp_all

section pool
variable (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t]

/-- `pool::is_known_root` reads the pool and its dynamic fields and leaves the world as it was. -/
theorem pool_known_root_world (p : _root_.essey_v4_pool.Pool.Pool t) (r : BoundedNat (2^256)) (w : World) :
    (_root_.essey_v4_pool.Pool.is_known_root t p r w).2 = w := by
  unfold _root_.essey_v4_pool.Pool.is_known_root _root_.essey_v4_pool.Pool.known_root
    _root_.essey_v4_pool.Pool.active _root_.essey_v4_pool.Pool.tree_no
  simp only []
  repeat' split
  all_goals rfl
end pool

/-- The Seal context of one viewer for one key id: `membership::seal_listing(id_from_bytes(id), sender)`
(`seal_policy.move:79`). -/
def viewerSeal (id : List (BoundedNat (2^8))) (ctx : _root_.Tx_context.TxContext) (w : World) :
    _root_.essey_v4_membership.Membership.SealContext :=
  (_root_.essey_v4_membership.Membership.seal_listing (_root_.Object.id_from_bytes id)
    (_root_.Tx_context.sender ctx) w).1

theorem seal_listing_world (room : _root_.Object.ID) (viewer : Address) (w : World) :
    _root_.essey_v4_membership.Membership.seal_listing room viewer w
      = ((_root_.essey_v4_membership.Membership.seal_listing room viewer w).1, w) := rfl

/-- `viewer_seal` (`seal_policy.move:78-81`) aborts exactly on nonce 0. -/
theorem viewer_seal_aborts_iff (id : List (BoundedNat (2^8))) (nonce : BoundedNat (2^256))
    (ctx : _root_.Tx_context.TxContext) (w : World) :
    viewer_seal.aborts id nonce ctx w = .NoAbort ↔ nonce ≠ 0 := by
  unfold viewer_seal.aborts
  have hs : _root_.essey_v4_membership.Membership.seal_listing.aborts (_root_.Object.id_from_bytes id)
      (_root_.Tx_context.sender ctx) w = .NoAbort := rfl
  simp only [hs]
  rw [ar_if_iff, bn_neq_iff]
  constructor
  · intro h hz
    exact h.1 (congrArg BoundedNat.val hz)
  · intro h
    exact ⟨fun hv => h (BoundedNat.ext hv), rfl⟩

theorem viewer_seal_eq (id : List (BoundedNat (2^8))) (nonce : BoundedNat (2^256))
    (ctx : _root_.Tx_context.TxContext) (w : World) (h : nonce ≠ 0) :
    viewer_seal id nonce ctx w = (viewerSeal id ctx w, w) := by
  have hn : BoundedNat.neq nonce (0 : BoundedNat (2^256)) = true :=
    (bn_neq_iff _ _).mpr (fun hv => h (BoundedNat.ext hv))
  unfold viewer_seal
  simp only [hn, if_true]
  rfl

/-- `request_seal` (`seal_policy.move:70-74`) returns exactly when the book is at the code's version, `id` is the
request key id of `(leaf, market)`, the book holds `leaf`, and the nonce is not 0. -/
theorem request_seal_aborts_iff (id : List (BoundedNat (2^8))) (book : _root_.essey_v4.State_book.StateBook)
    (leaf : BoundedNat (2^256)) (market : _root_.Object.ID) (nonce : BoundedNat (2^256))
    (ctx : _root_.Tx_context.TxContext) (w : World) :
    request_seal.aborts id book leaf market nonce ctx w = .NoAbort ↔
      _root_.essey_v4.State_book.check_version.aborts book = .NoAbort ∧
        id = (request_key_id leaf market w).1 ∧ (_root_.essey_v4.State_book.has_leaf book leaf w).1 = true
        ∧ nonce ≠ 0 := by
  unfold request_seal.aborts
  cases hv : _root_.essey_v4.State_book.check_version.aborts book
  case Aborted => simp
  simp only [true_and]
  have h1 : request_key_id.aborts leaf market w = .NoAbort := rfl
  have h3 : ∀ w', _root_.essey_v4.State_book.has_leaf.aborts book leaf w' = .NoAbort := fun _ => rfl
  generalize hk : request_key_id leaf market w = kp
  have hkw : kp.2 = w := by rw [← hk]; rfl
  obtain ⟨kid, w1⟩ := kp
  simp only at hkw
  subst hkw
  generalize hl : _root_.essey_v4.State_book.has_leaf book leaf w1 = lp
  have hlw : lp.2 = w1 := by rw [← hl]; rfl
  obtain ⟨has, w2⟩ := lp
  simp only at hlw
  subst hlw
  simp only [h1, h3, hl, ar_if_iff, viewer_seal_aborts_iff, beq_iff_eq]

theorem request_seal_eq (id : List (BoundedNat (2^8))) (book : _root_.essey_v4.State_book.StateBook)
    (leaf : BoundedNat (2^256)) (market : _root_.Object.ID) (nonce : BoundedNat (2^256))
    (ctx : _root_.Tx_context.TxContext) (w : World)
    (h : request_seal.aborts id book leaf market nonce ctx w = .NoAbort) :
    request_seal id book leaf market nonce ctx w = (viewerSeal id ctx w, w) := by
  obtain ⟨_, hid, hleaf, hn⟩ := (request_seal_aborts_iff id book leaf market nonce ctx w).mp h
  unfold request_seal
  generalize hk : request_key_id leaf market w = kp at hid
  have hkw : kp.2 = w := by rw [← hk]; rfl
  obtain ⟨kid, w1⟩ := kp
  simp only at hkw hid
  subst hkw
  generalize hl : _root_.essey_v4.State_book.has_leaf book leaf w1 = lp at hleaf
  have hlw : lp.2 = w1 := by rw [← hl]; rfl
  obtain ⟨has, w2⟩ := lp
  simp only at hlw hleaf
  subst hlw
  subst hid hleaf
  simp only [hl, beq_self_eq_true, if_true, viewer_seal_eq id nonce ctx w2 hn]

/-- With a pass proof accepted for the Seal context `sc`, `consume_for_seal` (`membership.move:230-235`) returns
exactly when the
pass key is a member key: the pass carries `key.role` and `some(seal)` (`membership.move:219-227`). -/
theorem pass_consumed_iff (key : _root_.essey_v4_membership.Membership.PassKey) (tag nonce : BoundedNat (2^256))
    (proof : List (BoundedNat (2^8))) (sc : _root_.essey_v4_membership.Membership.SealContext)
    (clock : _root_.Clock.Clock)
    (h : _root_.essey_v4_membership.Membership.from_proof_seal.aborts key tag proof sc nonce clock = .NoAbort) :
    _root_.essey_v4_membership.Membership.consume_for_seal.aborts
        (_root_.essey_v4_membership.Membership.from_proof_seal key tag proof sc nonce clock) sc = .NoAbort
      ↔ key.role = (0 : BoundedNat (2^8)) := by
  unfold _root_.essey_v4_membership.Membership.from_proof_seal.aborts at h
  obtain ⟨ht, h⟩ := ar_if_iff.mp h
  obtain ⟨hn, _⟩ := ar_if_iff.mp h
  unfold _root_.essey_v4_membership.Membership.from_proof_seal
    _root_.essey_v4_membership.Membership.consume_for_seal.aborts
  simp only [ht, hn, if_true]
  simp [_root_.MoveOption.some.aborts]
  exact bn_val_inj _ _

/-- One turn of the loop of `words` (`seal_policy.move:263-267`): the last element of the reversed list is
serialized next. -/
theorem words_step (i n : BoundedNat (2^64)) (acc : List (BoundedNat (2^8))) (l : List (BoundedNat (2^256)))
    (x : BoundedNat (2^256)) (h : BoundedNat.lt i n = true) :
    words.while_0 i acc (l ++ [x]) n = words.while_0 (BoundedNat.add i 1) (acc ++ bcsUIntLe 32 x.val) l n := by
  rw [words.while_0]
  simp only [h, if_true]
  simp [_root_.MoveVector.pop_back, _root_.MoveVector.append]
  rfl

theorem words_done (i n : BoundedNat (2^64)) (acc : List (BoundedNat (2^8))) (l : List (BoundedNat (2^256)))
    (h : BoundedNat.lt i n = false) : words.while_0 i acc l n = acc := by
  rw [words.while_0]
  simp [h, words.while_0.after]

/-- `words` of four field elements is their four 32-byte little-endian encodings in order. -/
theorem words4 (a b c d : BoundedNat (2^256)) :
    words [a, b, c, d]
      = bcsUIntLe 32 a.val ++ bcsUIntLe 32 b.val ++ bcsUIntLe 32 c.val ++ bcsUIntLe 32 d.val := by
  unfold words
  show words.while_0 0 [] ([d, c, b] ++ [a]) (4 : BoundedNat (2^64)) = _
  rw [words_step _ _ _ _ _ (by decide)]
  show words.while_0 _ _ ([d, c] ++ [b]) _ = _
  rw [words_step _ _ _ _ _ (by decide)]
  show words.while_0 _ _ ([d] ++ [c]) _ = _
  rw [words_step _ _ _ _ _ (by decide)]
  show words.while_0 _ _ ([] ++ [d]) _ = _
  rw [words_step _ _ _ _ _ (by decide), words_done _ _ _ _ (by decide)]
  simp

theorem words_aborts_step (i n : BoundedNat (2^64)) (acc : List (BoundedNat (2^8)))
    (l : List (BoundedNat (2^256))) (x : BoundedNat (2^256)) (h : BoundedNat.lt i n = true)
    (ha : BoundedNat.add_aborts i (1 : BoundedNat (2^64)) = false) :
    words.aborts.while_0 i acc (l ++ [x]) n
      = words.aborts.while_0 (BoundedNat.add i 1) (acc ++ bcsUIntLe 32 x.val) l n := by
  rw [words.aborts.while_0]
  unfold words.aborts.while_0_step
  simp only [h, if_true]
  simp [_root_.MoveVector.pop_back, _root_.MoveVector.pop_back.aborts, _root_.MoveVector.append, ha]
  rfl

theorem words_aborts_done (i n : BoundedNat (2^64)) (acc : List (BoundedNat (2^8)))
    (h : BoundedNat.lt i n = false) : words.aborts.while_0 i acc [] n = .NoAbort := by
  rw [words.aborts.while_0]
  unfold words.aborts.while_0_step
  simp [h, words.aborts.while_0.after, _root_.MoveVector.destroy_empty.aborts]

/-- `words` of four elements does not abort. -/
theorem words4_no_abort (a b c d : BoundedNat (2^256)) : words.aborts [a, b, c, d] = .NoAbort := by
  unfold words.aborts
  show words.aborts.while_0 0 [] ([d, c, b] ++ [a]) (4 : BoundedNat (2^64)) = _
  rw [words_aborts_step _ _ _ _ _ (by decide) (by decide)]
  show words.aborts.while_0 _ _ ([d, c] ++ [b]) _ = _
  rw [words_aborts_step _ _ _ _ _ (by decide) (by decide)]
  show words.aborts.while_0 _ _ ([d] ++ [c]) _ = _
  rw [words_aborts_step _ _ _ _ _ (by decide) (by decide)]
  show words.aborts.while_0 _ _ ([] ++ [d]) _ = _
  rw [words_aborts_step _ _ _ _ _ (by decide) (by decide), words_aborts_done _ _ _ (by decide)]

/-- The request key id of `(leaf, market)`: `blake2b256("ess4/req" ‖ bcs(market) ‖ bcs(leaf))`
(`seal_policy.move:39-44`; the bytes are `Proofs.KeyIds.request_key_id_eq`). -/
def reqKeyId (leaf : BoundedNat (2^256)) (market : _root_.Object.ID) (w : World) : List (BoundedNat (2^8)) :=
  (request_key_id leaf market w).1

theorem request_key_id_pair (leaf : BoundedNat (2^256)) (market : _root_.Object.ID) (w : World) :
    request_key_id leaf market w = (reqKeyId leaf market w, w) := rfl

/-- `state_book::has_leaf`: a record exists under `leaf` (`state_book.move:98`). -/
def hasLeaf (book : _root_.essey_v4.State_book.StateBook) (leaf : BoundedNat (2^256)) (w : World) : Bool :=
  (_root_.essey_v4.State_book.has_leaf book leaf w).1

theorem has_leaf_pair (book : _root_.essey_v4.State_book.StateBook) (leaf : BoundedNat (2^256)) (w : World) :
    _root_.essey_v4.State_book.has_leaf book leaf w = (hasLeaf book leaf w, w) := rfl

theorem seal_listing_pair (id : List (BoundedNat (2^8))) (ctx : _root_.Tx_context.TxContext) (w : World) :
    _root_.essey_v4_membership.Membership.seal_listing (_root_.Object.id_from_bytes id)
      (_root_.Tx_context.sender ctx) w = (viewerSeal id ctx w, w) := rfl

/-- The two halves of the funds-read bind of one read, `membership::funds_bind(&seal, nonce)`
(`membership.move:201-206`). -/
def bindLo (sc : _root_.essey_v4_membership.Membership.SealContext) (nonce : BoundedNat (2^256)) (w : World) :
    BoundedNat (2^256) :=
  (_root_.essey_v4_membership.Membership.funds_bind sc nonce w).1

def bindHi (sc : _root_.essey_v4_membership.Membership.SealContext) (nonce : BoundedNat (2^256)) (w : World) :
    BoundedNat (2^256) :=
  (_root_.essey_v4_membership.Membership.funds_bind sc nonce w).2.1

theorem funds_bind_pair (sc : _root_.essey_v4_membership.Membership.SealContext) (nonce : BoundedNat (2^256))
    (w : World) :
    _root_.essey_v4_membership.Membership.funds_bind sc nonce w = (bindLo sc nonce w, bindHi sc nonce w, w) := rfl

/-- The funds-read publics of one read: `words([root, fee_commit, bind_lo, bind_hi])` (`seal_policy.move:97-98`). -/
def fundsPublics (root commit : BoundedNat (2^256)) (sc : _root_.essey_v4_membership.Membership.SealContext)
    (nonce : BoundedNat (2^256)) (w : World) : List (BoundedNat (2^8)) :=
  words [root, commit, bindLo sc nonce w, bindHi sc nonce w]

section request
variable (t0 : Type) [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
variable (t1 : Type) [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]

/-- What `pool::is_known_root` answers: the active tree's ring, tree 0's ring, or a kept old root
(`pool.move:1037-1041`). -/
def poolKnows (p : _root_.essey_v4_pool.Pool.Pool t1) (r : BoundedNat (2^256)) (w : World) : Bool :=
  (_root_.essey_v4_pool.Pool.is_known_root t1 p r w).1

theorem pool_known_pair (p : _root_.essey_v4_pool.Pool.Pool t1) (r : BoundedNat (2^256)) (w : World) :
    _root_.essey_v4_pool.Pool.is_known_root t1 p r w = (poolKnows t1 p r w, w) :=
  Prod.ext rfl (pool_known_root_world t1 p r w)

/-- The tail of `approve_request!` (`seal_policy.move:95-98`), from the pool test on. -/
theorem request_cont_iff (root : BoundedNat (2^256)) (funds_proof : List (BoundedNat (2^8)))
    (sc : _root_.essey_v4_membership.Membership.SealContext) (pool_l : _root_.essey_v4_pool.Pool.Pool t1)
    (cfg_l : _root_.essey_v3_config.Fee_config.FeeConfig t1) (nonce : BoundedNat (2^256)) (w : World)
    (flag : Bool) :
    seal_approve_request.aborts.cont_0 t0 t1 root funds_proof sc pool_l cfg_l nonce w flag = .NoAbort ↔
      flag = true
        ∧ _root_.essey_v4_pool.Pool.is_known_root.aborts t1 pool_l root w = .NoAbort
        ∧ poolKnows t1 pool_l root w = true
        ∧ _root_.essey_v4_membership.Membership.funds_bind.aborts sc nonce w = .NoAbort
        ∧ _root_.essey_v4_pool.Funds_read_vk.verify.aborts
            (fundsPublics root (_root_.essey_v3_config.Fee_config.commit t1 cfg_l) sc nonce w) funds_proof
            = .NoAbort
        ∧ _root_.essey_v4_pool.Funds_read_vk.verify
            (fundsPublics root (_root_.essey_v3_config.Fee_config.commit t1 cfg_l) sc nonce w) funds_proof
            = true := by
  unfold seal_approve_request.aborts.cont_0
  simp only [pool_known_pair, funds_bind_pair, _root_.essey_v3_config.Fee_config.commit.aborts]
  constructor
  · intro h
    obtain ⟨hf, h⟩ := ar_if_iff.mp h
    obtain ⟨ha, h⟩ := ar_bind_iff.mp h
    obtain ⟨hk, h⟩ := ar_if_iff.mp h
    obtain ⟨hfb, h⟩ := ar_bind_iff.mp h
    obtain ⟨_, h⟩ := ar_bind_iff.mp h
    obtain ⟨hva, h⟩ := ar_bind_iff.mp h
    obtain ⟨hv, _⟩ := ar_if_iff.mp h
    exact ⟨hf, ha, hk, hfb, hva, hv⟩
  · rintro ⟨hf, ha, hk, hfb, hva, hv⟩
    exact ar_if_iff.mpr ⟨hf, ar_bind_iff.mpr ⟨ha, ar_if_iff.mpr ⟨hk, ar_bind_iff.mpr ⟨hfb, ar_bind_iff.mpr
      ⟨words4_no_abort _ _ _ _, ar_bind_iff.mpr ⟨hva, ar_if_iff.mpr ⟨hv, rfl⟩⟩⟩⟩⟩⟩⟩

/-- F6. The conditions of `seal_approve_request` (`seal_policy.move:49-68`), in the order the entry checks them. -/
def RequestApproves (id : List (BoundedNat (2^8))) (book : _root_.essey_v4.State_book.StateBook)
    (leaf : BoundedNat (2^256)) (m : _root_.essey_v3_market.Market.Market t0 t1)
    (pool_l : _root_.essey_v4_pool.Pool.Pool t1) (cfg_l : _root_.essey_v3_config.Fee_config.FeeConfig t1)
    (key : _root_.essey_v4_membership.Membership.PassKey) (tag nonce : BoundedNat (2^256))
    (pass_proof : List (BoundedNat (2^8))) (root : BoundedNat (2^256)) (funds_proof : List (BoundedNat (2^8)))
    (clock : _root_.Clock.Clock) (ctx : _root_.Tx_context.TxContext) (w : World) : Prop :=
  -- `:71` the book is at the code's version
  _root_.essey_v4.State_book.check_version.aborts book = .NoAbort ∧
  -- `:72` the id is the request key id of this leaf in this market
  id = reqKeyId leaf (_root_.Object.id (_root_.essey_v3_market.Market.Market t0 t1) m) w
  -- `:73` the book holds a record for the leaf
  ∧ hasLeaf book leaf w = true
  -- `:79` the nonce is not 0
  ∧ nonce ≠ 0
  -- `:66` the member pass proof is accepted for the Seal context of (id, sender) and this nonce
  ∧ _root_.essey_v4_membership.Membership.from_proof_seal.aborts key tag pass_proof (viewerSeal id ctx w) nonce
      clock = .NoAbort
  -- `:94` the pass key is a member key
  ∧ key.role = (0 : BoundedNat (2^8))
  -- `:95` the pool is the market's loan pool and the fee config is that pool's
  ∧ _root_.Object.id (_root_.essey_v4_pool.Pool.Pool t1) pool_l = _root_.essey_v3_market.Market.pool_l t0 t1 m
  ∧ _root_.Object.id (_root_.essey_v3_config.Fee_config.FeeConfig t1) cfg_l
      = _root_.essey_v4_pool.Pool.fee_cfg_id t1 pool_l
  -- `:96` the root is known to that pool (the lookup itself does not abort)
  ∧ _root_.essey_v4_pool.Pool.is_known_root.aborts t1 pool_l root w = .NoAbort
  ∧ poolKnows t1 pool_l root w = true
  -- `:97` the funds bind of this read is built
  ∧ _root_.essey_v4_membership.Membership.funds_bind.aborts (viewerSeal id ctx w) nonce w = .NoAbort
  -- `:98` the funds-read proof is well formed and verifies on [root, fee_commit, bind_lo, bind_hi]
  ∧ _root_.essey_v4_pool.Funds_read_vk.verify.aborts
      (fundsPublics root (_root_.essey_v3_config.Fee_config.commit t1 cfg_l) (viewerSeal id ctx w) nonce w)
      funds_proof = .NoAbort
  ∧ _root_.essey_v4_pool.Funds_read_vk.verify
      (fundsPublics root (_root_.essey_v3_config.Fee_config.commit t1 cfg_l) (viewerSeal id ctx w) nonce w)
      funds_proof = true

/-- F6, exact: `seal_approve_request` returns if and only if `RequestApproves` holds; otherwise it aborts. -/
theorem request_approves_iff (id : List (BoundedNat (2^8))) (book : _root_.essey_v4.State_book.StateBook)
    (leaf : BoundedNat (2^256)) (m : _root_.essey_v3_market.Market.Market t0 t1)
    (pool_l : _root_.essey_v4_pool.Pool.Pool t1) (cfg_l : _root_.essey_v3_config.Fee_config.FeeConfig t1)
    (key : _root_.essey_v4_membership.Membership.PassKey) (tag nonce : BoundedNat (2^256))
    (pass_proof : List (BoundedNat (2^8))) (root : BoundedNat (2^256)) (funds_proof : List (BoundedNat (2^8)))
    (clock : _root_.Clock.Clock) (ctx : _root_.Tx_context.TxContext) (w : World) :
    seal_approve_request.aborts t0 t1 id book leaf m pool_l cfg_l key tag nonce pass_proof root funds_proof clock
        ctx w = .NoAbort
      ↔ RequestApproves t0 t1 id book leaf m pool_l cfg_l key tag nonce pass_proof root funds_proof clock ctx w := by
  unfold seal_approve_request.aborts RequestApproves
  constructor
  · intro h
    obtain ⟨hrs, h⟩ := ar_bind_iff.mp h
    rw [request_seal_eq _ _ _ _ _ _ _ hrs] at h
    obtain ⟨hp, h⟩ := ar_bind_iff.mp h
    obtain ⟨hc, h⟩ := ar_bind_iff.mp h
    simp only [_root_.essey_v3_market.Market.pool_l.aborts, _root_.essey_v4_pool.Pool.fee_cfg_id.aborts] at h
    have hkey := (pass_consumed_iff _ _ _ _ _ _ hp).mp hc
    obtain ⟨hver, h1, h2, h3⟩ := (request_seal_aborts_iff _ _ _ _ _ _ _).mp hrs
    by_cases hpl : (_root_.Object.id (_root_.essey_v4_pool.Pool.Pool t1) pool_l
        == _root_.essey_v3_market.Market.pool_l t0 t1 m) = true
    · rw [if_pos hpl] at h
      obtain ⟨hflag, ha, hk, hfb, hva, hv⟩ := (request_cont_iff t0 t1 _ _ _ _ _ _ _ _).mp h
      exact ⟨hver, h1, h2, h3, hp, hkey, beq_iff_eq.mp hpl, beq_iff_eq.mp hflag, ha, hk, hfb, hva, hv⟩
    · rw [if_neg hpl] at h
      exact absurd ((request_cont_iff t0 t1 _ _ _ _ _ _ _ _).mp h).1 (by simp)
  · rintro ⟨hver, h1, h2, h3, hp, hkey, hpl, hcfg, ha, hk, hfb, hva, hv⟩
    have hrs := (request_seal_aborts_iff id book leaf _ nonce ctx w).mpr ⟨hver, h1, h2, h3⟩
    refine ar_bind_iff.mpr ⟨hrs, ?_⟩
    rw [request_seal_eq _ _ _ _ _ _ _ hrs]
    refine ar_bind_iff.mpr ⟨hp, ar_bind_iff.mpr ⟨(pass_consumed_iff _ _ _ _ _ _ hp).mpr hkey, ?_⟩⟩
    simp only [_root_.essey_v3_market.Market.pool_l.aborts, _root_.essey_v4_pool.Pool.fee_cfg_id.aborts, hpl,
      hcfg, beq_self_eq_true, if_true]
    exact (request_cont_iff t0 t1 _ _ _ _ _ _ _ _).mpr ⟨rfl, ha, hk, hfb, hva, hv⟩

end request

theorem request_seal_world (id : List (BoundedNat (2^8))) (book : _root_.essey_v4.State_book.StateBook)
    (leaf : BoundedNat (2^256)) (market : _root_.Object.ID) (nonce : BoundedNat (2^256))
    (ctx : _root_.Tx_context.TxContext) (w : World) : (request_seal id book leaf market nonce ctx w).2 = w := by
  unfold request_seal viewer_seal
  simp only [request_key_id_pair, has_leaf_pair, seal_listing_pair]
  repeat' split
  all_goals rfl

/-- The Seal context `request_seal` hands on. -/
def reqSeal (id : List (BoundedNat (2^8))) (book : _root_.essey_v4.State_book.StateBook)
    (leaf : BoundedNat (2^256)) (market : _root_.Object.ID) (nonce : BoundedNat (2^256))
    (ctx : _root_.Tx_context.TxContext) (w : World) : _root_.essey_v4_membership.Membership.SealContext :=
  (request_seal id book leaf market nonce ctx w).1

theorem request_seal_pair (id : List (BoundedNat (2^8))) (book : _root_.essey_v4.State_book.StateBook)
    (leaf : BoundedNat (2^256)) (market : _root_.Object.ID) (nonce : BoundedNat (2^256))
    (ctx : _root_.Tx_context.TxContext) (w : World) :
    request_seal id book leaf market nonce ctx w = (reqSeal id book leaf market nonce ctx w, w) :=
  Prod.ext rfl (request_seal_world id book leaf market nonce ctx w)

section request_spec
variable (t0 : Type) [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
variable (t1 : Type) [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]
variable (id : List (BoundedNat (2^8))) (book : _root_.essey_v4.State_book.StateBook)
  (leaf : BoundedNat (2^256)) (m : _root_.essey_v3_market.Market.Market t0 t1)
  (pool_l : _root_.essey_v4_pool.Pool.Pool t1) (cfg_l : _root_.essey_v3_config.Fee_config.FeeConfig t1)
  (key : _root_.essey_v4_membership.Membership.PassKey) (tag nonce : BoundedNat (2^256))
  (pass_proof : List (BoundedNat (2^8))) (root : BoundedNat (2^256)) (funds_proof : List (BoundedNat (2^8)))
  (clock : _root_.Clock.Clock) (ctx : _root_.Tx_context.TxContext) (w : World)

/-- The policy writes nothing: the world after the call is the world before it. -/
theorem request_world : seal_approve_request t0 t1 id book leaf m pool_l cfg_l key tag nonce pass_proof root
    funds_proof clock ctx w = w := by
  unfold seal_approve_request
  simp only [request_seal_pair, pool_known_pair, funds_bind_pair]
  repeat' split
  all_goals rfl

end request_spec

/-- The keeper key id of a leaf: `blake2b256("ess4/kpr" ‖ bcs(leaf))` (`outer.move:38-42`; the bytes are
`Proofs.KeyIds.keeper_key_id_eq`). -/
def kprKeyId (leaf : BoundedNat (2^256)) (w : World) : List (BoundedNat (2^8)) :=
  (_root_.essey_v4.Outer.keeper_key_id leaf w).1

theorem keeper_key_id_pair (leaf : BoundedNat (2^256)) (w : World) :
    _root_.essey_v4.Outer.keeper_key_id leaf w = (kprKeyId leaf w, w) := rfl

/-- `keeper_seal` (`seal_policy.move:199-202`) returns exactly when `id` is the keeper key id of the leaf and the
nonce is not 0. -/
theorem keeper_seal_aborts_iff (id : List (BoundedNat (2^8))) (st_leaf nonce : BoundedNat (2^256))
    (ctx : _root_.Tx_context.TxContext) (w : World) :
    keeper_seal.aborts id st_leaf nonce ctx w = .NoAbort ↔ id = kprKeyId st_leaf w ∧ nonce ≠ 0 := by
  unfold keeper_seal.aborts
  have h1 : _root_.essey_v4.Outer.keeper_key_id.aborts st_leaf w = .NoAbort := rfl
  simp only [h1, keeper_key_id_pair, ar_if_iff, viewer_seal_aborts_iff, beq_iff_eq]

theorem keeper_seal_eq (id : List (BoundedNat (2^8))) (st_leaf nonce : BoundedNat (2^256))
    (ctx : _root_.Tx_context.TxContext) (w : World) (h : keeper_seal.aborts id st_leaf nonce ctx w = .NoAbort) :
    keeper_seal id st_leaf nonce ctx w = (viewerSeal id ctx w, w) := by
  obtain ⟨hid, hn⟩ := (keeper_seal_aborts_iff id st_leaf nonce ctx w).mp h
  unfold keeper_seal
  simp only [keeper_key_id_pair, hid, beq_self_eq_true, if_true, viewer_seal_eq _ nonce ctx w hn]

/-- What `state_book::is_known_root` answers: the current tree's ring or the final root of a rolled tree
(`state_book.move:138-140`). -/
def bookKnows (book : _root_.essey_v4.State_book.StateBook) (root : BoundedNat (2^256)) (w : World) : Bool :=
  (_root_.essey_v4.State_book.is_known_root book root w).1

theorem book_known_pair (book : _root_.essey_v4.State_book.StateBook) (root : BoundedNat (2^256)) (w : World) :
    _root_.essey_v4.State_book.is_known_root book root w = (bookKnows book root w, w) := by
  refine Prod.ext rfl ?_
  unfold _root_.essey_v4.State_book.is_known_root
  simp only []
  split <;> rfl

/-- What `state_book::is_known_imt_root` answers: a root of the spent IMT's ring, or the empty tree's root before the
first insert (`state_book.move` `is_known_imt_root`, `spent_imt.move:57-61`). -/
def imtKnows (book : _root_.essey_v4.State_book.StateBook) (root : BoundedNat (2^256)) (w : World) : Bool :=
  (_root_.essey_v4.State_book.is_known_imt_root book root w).1

theorem imt_known_pair (book : _root_.essey_v4.State_book.StateBook) (root : BoundedNat (2^256)) (w : World) :
    _root_.essey_v4.State_book.is_known_imt_root book root w = (imtKnows book root w, w) := by
  refine Prod.ext rfl ?_
  unfold _root_.essey_v4.State_book.is_known_imt_root _root_.essey_v4.Spent_imt.is_known_root
  simp only [dynamic_field_has_snd]
  split <;> simp [dynamic_field_borrow_snd]

/-- `KEEPER_X` and `KEEPER_Y` as the generated model holds them (`keeper_key.move:6-7`). -/
def keeperX : BoundedNat (2^256) :=
  _root_.essey_v4.Keeper_key.large_uint_u256_3115195194581566608546051051654435620638611577651266936392135122833281923383

def keeperY : BoundedNat (2^256) :=
  _root_.essey_v4.Keeper_key.large_uint_u256_18916649078241821902995120848256834946114800886901507603478391788132963576857

/-- F7, the part every keeper-read entry shares before it reads a price (`seal_policy.move:141-143`, `:251-254`). -/
def ReadHead (id : List (BoundedNat (2^8))) (book : _root_.essey_v4.State_book.StateBook)
    (key : _root_.essey_v4_membership.Membership.PassKey) (tag nonce : BoundedNat (2^256))
    (pass_proof : List (BoundedNat (2^8))) (st_root st_leaf : BoundedNat (2^256)) (imt_root : BoundedNat (2^256))
    (clock : _root_.Clock.Clock) (ctx : _root_.Tx_context.TxContext) (w : World) : Prop :=
  -- `:200` the id is the keeper key id of the leaf the proof is about
  id = kprKeyId st_leaf w
  -- `:79` the nonce is not 0
  ∧ nonce ≠ 0
  -- `:142` the member pass proof is accepted for the Seal context of (id, sender) and this nonce
  ∧ _root_.essey_v4_membership.Membership.from_proof_seal.aborts key tag pass_proof (viewerSeal id ctx w) nonce
      clock = .NoAbort
  -- `:251` the pass key is a member key
  ∧ key.role = (0 : BoundedNat (2^8))
  -- `:252` the book is at the code's version
  ∧ _root_.essey_v4.State_book.check_version.aborts book = .NoAbort
  -- `:253` the state root is known to the book (the lookup itself does not abort)
  ∧ _root_.essey_v4.State_book.is_known_root.aborts book st_root w = .NoAbort
  ∧ bookKnows book st_root w = true
  -- `:254` the spent-IMT root is one of the book's ring (`state_book::is_known_imt_root`)
  ∧ _root_.essey_v4.State_book.is_known_imt_root.aborts book imt_root w = .NoAbort
  ∧ imtKnows book imt_root w = true

section keeper
variable (t0 : Type) [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
variable (t1 : Type) [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]
variable (id : List (BoundedNat (2^8))) (book : _root_.essey_v4.State_book.StateBook)
  (pool_l : _root_.essey_v4_pool.Pool.Pool t1) (pool_c : _root_.essey_v4_pool.Pool.Pool t0)
  (m : _root_.essey_v3_market.Market.Market t0 t1)
  (cfg_l : _root_.essey_v3_config.Fee_config.FeeConfig t1) (cfg_c : _root_.essey_v3_config.Fee_config.FeeConfig t0)
  (key : _root_.essey_v4_membership.Membership.PassKey) (tag nonce : BoundedNat (2^256))
  (pass_proof proof : List (BoundedNat (2^8))) (st_root st_null st_leaf root_l : BoundedNat (2^256))
  (nulls_l leaves_l : List (BoundedNat (2^256))) (encs_l : List (List (BoundedNat (2^8))))
  (root_c : BoundedNat (2^256)) (nulls_c leaves_c : List (BoundedNat (2^256)))
  (encs_c : List (List (BoundedNat (2^8)))) (delivery : List (BoundedNat (2^256))) (h1 : BoundedNat (2^256))
  (p_down p_up_spot p_up_ema now_s : BoundedNat (2^64)) (blobs : List (List (BoundedNat (2^8))))
  (imt_root : BoundedNat (2^256)) (clock : _root_.Clock.Clock) (ctx : _root_.Tx_context.TxContext) (w : World)

/-- The eight publics of a keeper read on reading `r` with keeper point `(kx, ky)`: what
`action::checked_publics` returns with slot `DOM_V4KREAD` (`seal_policy.move:255-259`). -/
def kreadPublics (r : _root_.essey_v3_market.Price.Reading) (kx ky : BoundedNat (2^256)) :
    List (BoundedNat (2^8)) :=
  (_root_.essey_v4.Action.checked_publics t0 t1 pool_l pool_c m r cfg_l cfg_c st_root st_null st_leaf root_l nulls_l
      leaves_l encs_l root_c nulls_c leaves_c
      encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs clock
      _root_.essey_v4.Domains.dom_v4kread kx ky imt_root w).1

/-- F7, the part after the reading `r` is taken (`seal_policy.move:255-260`). -/
def ReadTail (r : _root_.essey_v3_market.Price.Reading) (kx ky : BoundedNat (2^256)) : Prop :=
  -- `:255-259` every check of `action::checked_publics` passes on `r`, with slot `DOM_V4KREAD` and `(kx, ky)`
  _root_.essey_v4.Action.checked_publics.aborts t0 t1 pool_l pool_c m r cfg_l cfg_c st_root st_null st_leaf root_l
      nulls_l leaves_l encs_l root_c nulls_c leaves_c
      encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs clock
      _root_.essey_v4.Domains.dom_v4kread kx ky imt_root w = .NoAbort
  -- `:260` the `loan_action` proof is well formed and verifies on those publics
  ∧ _root_.essey_v4.Loan_action_vk.verify.aborts
      (kreadPublics t0 t1 pool_l pool_c m cfg_l cfg_c st_root st_null st_leaf root_l nulls_l leaves_l encs_l root_c
        nulls_c leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs imt_root clock w r kx ky) proof = .NoAbort
  ∧ _root_.essey_v4.Loan_action_vk.verify
      (kreadPublics t0 t1 pool_l pool_c m cfg_l cfg_c st_root st_null st_leaf root_l nulls_l leaves_l encs_l root_c
        nulls_c leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs imt_root clock w r kx ky) proof = true

/-- The `ext` digest `action::checked_publics` returns beside the publics. -/
def kreadExt (r : _root_.essey_v3_market.Price.Reading) (kx ky : BoundedNat (2^256)) : BoundedNat (2^256) :=
  (_root_.essey_v4.Action.checked_publics t0 t1 pool_l pool_c m r cfg_l cfg_c st_root st_null st_leaf root_l nulls_l
      leaves_l encs_l root_c nulls_c leaves_c
      encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs clock
      _root_.essey_v4.Domains.dom_v4kread kx ky imt_root w).2.1

/-- `action::checked_publics` writes nothing. -/
theorem cp_pair (r : _root_.essey_v3_market.Price.Reading) (kx ky : BoundedNat (2^256)) :
    _root_.essey_v4.Action.checked_publics t0 t1 pool_l pool_c m r cfg_l cfg_c st_root st_null st_leaf root_l nulls_l
        leaves_l encs_l root_c nulls_c leaves_c
      encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs clock
        _root_.essey_v4.Domains.dom_v4kread kx ky imt_root w
      = (kreadPublics t0 t1 pool_l pool_c m cfg_l cfg_c st_root st_null st_leaf root_l nulls_l leaves_l encs_l root_c
          nulls_c
      leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs imt_root clock w r kx ky,
        kreadExt t0 t1 pool_l pool_c m cfg_l cfg_c st_root st_null st_leaf root_l nulls_l leaves_l encs_l root_c nulls_c
      leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs imt_root clock w r kx ky, w) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  unfold _root_.essey_v4.Action.checked_publics _root_.essey_v4.Action.publics_of
  simp only []
  repeat' split
  all_goals rfl

theorem keeper_seal_world : (keeper_seal id st_leaf nonce ctx w).2 = w := by
  unfold keeper_seal viewer_seal
  simp only [keeper_key_id_pair, seal_listing_pair]
  repeat' split
  all_goals rfl

/-- The Seal context `keeper_seal` hands on. -/
def kprSeal : _root_.essey_v4_membership.Membership.SealContext := (keeper_seal id st_leaf nonce ctx w).1

theorem keeper_seal_pair : keeper_seal id st_leaf nonce ctx w = (kprSeal id nonce st_leaf ctx w, w) :=
  Prod.ext rfl (keeper_seal_world id nonce st_leaf ctx w)

/-- The tail of `approve_keeper_read!` (`seal_policy.move:255-260`) as `seal_approve_keeper_read` runs it. -/
theorem seal_approve_keeper_read_cont_iff (price : _root_.PythProCompatible.Price_info.PriceInfoObject) (kx ky :
    BoundedNat (2^256)) :
    seal_approve_keeper_read.aborts.cont_0.cont_0 t0 t1 proof st_root st_null st_leaf root_l nulls_l leaves_l encs_l root_c
        nulls_c leaves_c encs_c
        delivery h1 p_down p_up_spot p_up_ema now_s pool_l blobs imt_root clock pool_c m kx ky price cfg_l cfg_c w
        = .NoAbort
      ↔ read_pyth.aborts t0 t1 m price clock = .NoAbort ∧ ReadTail t0 t1 pool_l pool_c m cfg_l cfg_c proof st_root
          st_null st_leaf root_l nulls_l
          leaves_l encs_l root_c nulls_c leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs imt_root clock w
          (read_pyth t0 t1 m price clock) kx ky := by
  unfold seal_approve_keeper_read.aborts.cont_0.cont_0 ReadTail kreadPublics
  simp only [_root_.essey_v4.Domains.dom_v4kread.aborts]
  constructor
  · intro h
    obtain ⟨hr, h⟩ := ar_bind_iff.mp h
    obtain ⟨hc, h⟩ := ar_bind_iff.mp h
    obtain ⟨hva, h⟩ := ar_bind_iff.mp h
    obtain ⟨hv, _⟩ := ar_if_iff.mp h
    exact ⟨hr, hc, hva, hv⟩
  · rintro ⟨hr, hc, hva, hv⟩
    exact ar_bind_iff.mpr ⟨hr, ar_bind_iff.mpr ⟨hc, ar_bind_iff.mpr ⟨hva, ar_if_iff.mpr ⟨hv, rfl⟩⟩⟩⟩

/-- F7, exact, for `seal_approve_keeper_read` (`seal_policy.move:105-149`): it returns if and only if the keeper-read
conditions hold on the reading
it takes from its price object; otherwise it aborts. -/
theorem seal_approve_keeper_read_iff (price : _root_.PythProCompatible.Price_info.PriceInfoObject) :
    seal_approve_keeper_read.aborts t0 t1 id book pool_l pool_c m price cfg_l cfg_c key tag nonce pass_proof proof
        st_root st_null
        st_leaf root_l nulls_l leaves_l encs_l root_c nulls_c leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema
        now_s blobs imt_root clock ctx w = .NoAbort
      ↔ ReadHead id book key tag nonce pass_proof st_root st_leaf imt_root clock ctx w
        ∧ read_pyth.aborts t0 t1 m price clock = .NoAbort
        ∧ ReadTail t0 t1 pool_l pool_c m cfg_l cfg_c proof st_root st_null st_leaf root_l nulls_l leaves_l encs_l
            root_c nulls_c leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs imt_root clock w (read_pyth t0 t1
                m price clock)
            keeperX keeperY := by
  unfold seal_approve_keeper_read.aborts ReadHead
  rw [Proofs.KeeperPoint.point_eq]
  constructor
  · intro h
    obtain ⟨hks, h⟩ := ar_bind_iff.mp h
    rw [keeper_seal_eq _ _ _ _ _ hks] at h
    obtain ⟨hp, h⟩ := ar_bind_iff.mp h
    obtain ⟨_, h⟩ := ar_bind_iff.mp h
    obtain ⟨hc, h⟩ := ar_bind_iff.mp h
    obtain ⟨hver, h⟩ := ar_bind_iff.mp h
    obtain ⟨hka, h⟩ := ar_bind_iff.mp h
    rw [book_known_pair] at h
    obtain ⟨hk, h⟩ := ar_if_iff.mp h
    obtain ⟨hia, h⟩ := ar_bind_iff.mp h
    rw [imt_known_pair] at h
    obtain ⟨hik, h⟩ := ar_if_iff.mp h
    have hkey := (pass_consumed_iff _ _ _ _ _ _ hp).mp hc
    obtain ⟨h1', h2'⟩ := (keeper_seal_aborts_iff _ _ _ _ _).mp hks
    obtain ⟨hr, ht⟩ := (seal_approve_keeper_read_cont_iff t0 t1 pool_l pool_c m cfg_l cfg_c proof st_root st_null
        st_leaf root_l
      nulls_l leaves_l encs_l root_c nulls_c leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs imt_root clock
      w price _ _).mp h
    exact ⟨⟨h1', h2', hp, hkey, hver, hka, hk, hia, hik⟩, hr, ht⟩
  · rintro ⟨⟨h1', h2', hp, hkey, hver, hka, hk, hia, hik⟩, hr, ht⟩
    have hks := (keeper_seal_aborts_iff id st_leaf nonce ctx w).mpr ⟨h1', h2'⟩
    refine ar_bind_iff.mpr ⟨hks, ?_⟩
    rw [keeper_seal_eq _ _ _ _ _ hks]
    refine ar_bind_iff.mpr ⟨hp, ar_bind_iff.mpr ⟨Proofs.KeeperPoint.point_no_abort, ar_bind_iff.mpr
      ⟨(pass_consumed_iff _ _ _ _ _ _ hp).mpr hkey, ar_bind_iff.mpr ⟨hver, ar_bind_iff.mpr ⟨hka, ?_⟩⟩⟩⟩⟩
    rw [book_known_pair]
    refine ar_if_iff.mpr ⟨hk, ar_bind_iff.mpr ⟨hia, ?_⟩⟩
    rw [imt_known_pair]
    exact ar_if_iff.mpr ⟨hik, (seal_approve_keeper_read_cont_iff t0 t1 pool_l pool_c m cfg_l cfg_c proof st_root
        st_null st_leaf
      root_l nulls_l leaves_l encs_l root_c nulls_c leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs
      imt_root clock w price _ _).mpr ⟨hr, ht⟩⟩

/-- The tail of `approve_keeper_read!` (`seal_policy.move:255-260`) as `seal_approve_keeper_read_standin` runs it. -/
theorem seal_approve_keeper_read_standin_cont_iff (price : _root_.essey_v3_oracle_local.Standin.PriceInfoObject) (kx
    ky : BoundedNat (2^256)) :
    seal_approve_keeper_read_standin.aborts.cont_0.cont_0 t0 t1 proof st_root st_null st_leaf root_l nulls_l leaves_l encs_l
        root_c nulls_c leaves_c encs_c
        delivery h1 p_down p_up_spot p_up_ema now_s pool_l blobs imt_root clock pool_c m kx ky price cfg_l cfg_c w
        = .NoAbort
      ↔ _root_.essey_v3_oracle_local.Standin_oracle.read.aborts price clock = .NoAbort ∧ ReadTail t0 t1 pool_l pool_c
          m cfg_l cfg_c proof st_root st_null st_leaf root_l nulls_l
          leaves_l encs_l root_c nulls_c leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs imt_root clock w
          (_root_.essey_v3_oracle_local.Standin_oracle.read price clock) kx ky := by
  unfold seal_approve_keeper_read_standin.aborts.cont_0.cont_0 ReadTail kreadPublics
  simp only [_root_.essey_v4.Domains.dom_v4kread.aborts]
  constructor
  · intro h
    obtain ⟨hr, h⟩ := ar_bind_iff.mp h
    obtain ⟨hc, h⟩ := ar_bind_iff.mp h
    obtain ⟨hva, h⟩ := ar_bind_iff.mp h
    obtain ⟨hv, _⟩ := ar_if_iff.mp h
    exact ⟨hr, hc, hva, hv⟩
  · rintro ⟨hr, hc, hva, hv⟩
    exact ar_bind_iff.mpr ⟨hr, ar_bind_iff.mpr ⟨hc, ar_bind_iff.mpr ⟨hva, ar_if_iff.mpr ⟨hv, rfl⟩⟩⟩⟩

/-- F7, exact, for `seal_approve_keeper_read_standin` (`seal_policy.move:152-197`): it returns if and only if the
keeper-read conditions hold on the reading
it takes from its price object; otherwise it aborts. -/
theorem seal_approve_keeper_read_standin_iff (price : _root_.essey_v3_oracle_local.Standin.PriceInfoObject) :
    seal_approve_keeper_read_standin.aborts t0 t1 id book pool_l pool_c m price cfg_l cfg_c key tag nonce pass_proof
        proof st_root st_null
        st_leaf root_l nulls_l leaves_l encs_l root_c nulls_c leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema
        now_s blobs imt_root clock ctx w = .NoAbort
      ↔ ReadHead id book key tag nonce pass_proof st_root st_leaf imt_root clock ctx w
        ∧ _root_.essey_v3_oracle_local.Standin_oracle.read.aborts price clock = .NoAbort
        ∧ ReadTail t0 t1 pool_l pool_c m cfg_l cfg_c proof st_root st_null st_leaf root_l nulls_l leaves_l encs_l
            root_c nulls_c leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs imt_root clock w
                (_root_.essey_v3_oracle_local.Standin_oracle.read price clock)
            keeperX keeperY := by
  unfold seal_approve_keeper_read_standin.aborts ReadHead
  rw [Proofs.KeeperPoint.point_eq]
  constructor
  · intro h
    obtain ⟨hks, h⟩ := ar_bind_iff.mp h
    rw [keeper_seal_eq _ _ _ _ _ hks] at h
    obtain ⟨hp, h⟩ := ar_bind_iff.mp h
    obtain ⟨_, h⟩ := ar_bind_iff.mp h
    obtain ⟨hc, h⟩ := ar_bind_iff.mp h
    obtain ⟨hver, h⟩ := ar_bind_iff.mp h
    obtain ⟨hka, h⟩ := ar_bind_iff.mp h
    rw [book_known_pair] at h
    obtain ⟨hk, h⟩ := ar_if_iff.mp h
    obtain ⟨hia, h⟩ := ar_bind_iff.mp h
    rw [imt_known_pair] at h
    obtain ⟨hik, h⟩ := ar_if_iff.mp h
    have hkey := (pass_consumed_iff _ _ _ _ _ _ hp).mp hc
    obtain ⟨h1', h2'⟩ := (keeper_seal_aborts_iff _ _ _ _ _).mp hks
    obtain ⟨hr, ht⟩ := (seal_approve_keeper_read_standin_cont_iff t0 t1 pool_l pool_c m cfg_l cfg_c proof st_root
        st_null st_leaf root_l
      nulls_l leaves_l encs_l root_c nulls_c leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs imt_root clock
      w price _ _).mp h
    exact ⟨⟨h1', h2', hp, hkey, hver, hka, hk, hia, hik⟩, hr, ht⟩
  · rintro ⟨⟨h1', h2', hp, hkey, hver, hka, hk, hia, hik⟩, hr, ht⟩
    have hks := (keeper_seal_aborts_iff id st_leaf nonce ctx w).mpr ⟨h1', h2'⟩
    refine ar_bind_iff.mpr ⟨hks, ?_⟩
    rw [keeper_seal_eq _ _ _ _ _ hks]
    refine ar_bind_iff.mpr ⟨hp, ar_bind_iff.mpr ⟨Proofs.KeeperPoint.point_no_abort, ar_bind_iff.mpr
      ⟨(pass_consumed_iff _ _ _ _ _ _ hp).mpr hkey, ar_bind_iff.mpr ⟨hver, ar_bind_iff.mpr ⟨hka, ?_⟩⟩⟩⟩⟩
    rw [book_known_pair]
    refine ar_if_iff.mpr ⟨hk, ar_bind_iff.mpr ⟨hia, ?_⟩⟩
    rw [imt_known_pair]
    exact ar_if_iff.mpr ⟨hik, (seal_approve_keeper_read_standin_cont_iff t0 t1 pool_l pool_c m cfg_l cfg_c proof
        st_root st_null st_leaf
      root_l nulls_l leaves_l encs_l root_c nulls_c leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs
      imt_root clock w price _ _).mpr ⟨hr, ht⟩⟩

/-- `seal_approve_keeper_read` writes nothing. -/
theorem seal_approve_keeper_read_world (price : _root_.PythProCompatible.Price_info.PriceInfoObject) :
    seal_approve_keeper_read t0 t1 id book pool_l pool_c m price cfg_l cfg_c key tag nonce pass_proof proof st_root
        st_null
      st_leaf root_l nulls_l leaves_l encs_l root_c nulls_c leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema now_s
      blobs imt_root clock ctx w = w := by
  unfold seal_approve_keeper_read
  simp only [keeper_seal_pair, book_known_pair, imt_known_pair, Proofs.KeeperPoint.point_eq, cp_pair]
  repeat' split
  all_goals rfl


/-- `seal_approve_keeper_read_standin` writes nothing. -/
theorem seal_approve_keeper_read_standin_world (price : _root_.essey_v3_oracle_local.Standin.PriceInfoObject) :
    seal_approve_keeper_read_standin t0 t1 id book pool_l pool_c m price cfg_l cfg_c key tag nonce pass_proof proof
        st_root st_null
      st_leaf root_l nulls_l leaves_l encs_l root_c nulls_c leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema now_s
      blobs imt_root clock ctx w = w := by
  unfold seal_approve_keeper_read_standin
  simp only [keeper_seal_pair, book_known_pair, imt_known_pair, Proofs.KeeperPoint.point_eq, cp_pair]
  repeat' split
  all_goals rfl


end keeper

end Proofs.Policy
