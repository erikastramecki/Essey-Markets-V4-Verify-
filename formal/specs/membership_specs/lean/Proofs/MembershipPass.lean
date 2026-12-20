import essey_v4_membership.Membership
import Proofs.MembershipBase

/-! M4 of `membership.move`: which passes each consume variant accepts. One class per variant, stated over the
fields of the pass, and for each variant: the call returns exactly on its class, and then returns the pass's tag
and room. Lean-only: `Membership` has private fields and the package has no spec accessor. -/
namespace Proofs.MembershipPass

open essey_v4_membership.Membership Proofs.MembershipBase

/-- `n0.is_none()` (membership.move:241). -/
def NoN0 (m : Membership) : Prop := m.n0.vec = []

/-- membership.move:239-242. -/
def ConsumeClass (m : Membership) : Prop :=
  m.role.val = 0 ∧ m.domain.val ≠ 4 ∧ NoN0 m ∧ m.nonce.val = 0

/-- membership.move:256-258. -/
def DepositClass (m : Membership) : Prop :=
  m.role.val = 0 ∧ m.domain.val ≠ 4 ∧ NoN0 m

/-- membership.move:248-250. -/
def SpendClass (m : Membership) (spend_n0 : BoundedNat (2^256)) : Prop :=
  m.role.val = 0 ∧ m.n0.vec = [spend_n0] ∧ m.nonce.val = 0

/-- membership.move:232-233. -/
def SealClass (m : Membership) (expected : SealContext) : Prop :=
  m.role.val = 0 ∧ m.seal_.vec = [expected]

/-- membership.move:264-268. -/
def KeeperClass (m : Membership) (registry : _root_.Object.ID) : Prop :=
  m.role.val = 1 ∧ m.domain.val = 3 ∧ m.room = registry ∧ NoN0 m ∧ m.nonce.val = 0

/-- membership.move:276-280. -/
def KeeperReadClass (m : Membership) (registry : _root_.Object.ID) : Prop :=
  m.role.val = 1 ∧ m.domain.val = 3 ∧ m.room = registry ∧ NoN0 m ∧ m.nonce.val ≠ 0

theorem opt_eq_some {α : Type} [DecidableEq α] [Inhabited α] (o : _root_.MoveOption.MoveOption α) (x : α) :
    (o == _root_.MoveOption.some α x) = decide (o.vec = [x]) := by
  cases o with
  | mk v =>
    by_cases h : v = [x] <;> simp [_root_.MoveOption.some, _root_.MoveVector.singleton, h]

theorem opt_eq_mk {α : Type} (o : _root_.MoveOption.MoveOption α) (v : List α) : (o = ⟨v⟩) = (o.vec = v) := by
  cases o
  simp

theorem consume_returns_iff (m : Membership) : consume.aborts m = .NoAbort ↔ ConsumeClass m := by
  unfold consume.aborts ConsumeClass NoN0
  simp only [eq_dec, neq_dec, v8_0, v8_4, v256_0, _root_.MoveOption.is_none, _root_.MoveOption.is_none.aborts,
    _root_.MoveVector.is_empty, List.isEmpty_iff, decide_eq_true_eq]
  by_cases h1 : m.role.val = 0 <;> by_cases h2 : m.domain.val = 4 <;> by_cases h3 : m.n0.vec = [] <;>
    by_cases h4 : m.nonce.val = 0 <;> simp [h1, h2, h3, h4]

theorem consume_result (m : Membership) (h : ConsumeClass m) : consume m = (m.tag, m.room) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold NoN0 at h3
  unfold consume
  simp [eq_dec, neq_dec, v8_0, v8_4, v256_0, _root_.MoveOption.is_none, _root_.MoveVector.is_empty, h1, h2, h3, h4]

theorem consume_for_deposit_returns_iff (m : Membership) :
    consume_for_deposit.aborts m = .NoAbort ↔ DepositClass m := by
  unfold consume_for_deposit.aborts DepositClass NoN0
  simp only [eq_dec, neq_dec, v8_0, v8_4, _root_.MoveOption.is_none, _root_.MoveOption.is_none.aborts,
    _root_.MoveVector.is_empty, List.isEmpty_iff, decide_eq_true_eq]
  by_cases h1 : m.role.val = 0 <;> by_cases h2 : m.domain.val = 4 <;> by_cases h3 : m.n0.vec = [] <;>
    simp [h1, h2, h3]

theorem consume_for_deposit_result (m : Membership) (h : DepositClass m) :
    consume_for_deposit m = (m.tag, m.room) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold NoN0 at h3
  unfold consume_for_deposit
  simp [eq_dec, neq_dec, v8_0, v8_4, _root_.MoveOption.is_none, _root_.MoveVector.is_empty, h1, h2, h3]

theorem consume_for_spend_returns_iff (m : Membership) (spend_n0 : BoundedNat (2^256)) :
    consume_for_spend.aborts m spend_n0 = .NoAbort ↔ SpendClass m spend_n0 := by
  unfold consume_for_spend.aborts SpendClass
  simp only [eq_dec, v8_0, v256_0, opt_eq_some, _root_.MoveOption.some.aborts, decide_eq_true_eq]
  by_cases h1 : m.role.val = 0 <;> by_cases h3 : m.n0.vec = [spend_n0] <;> by_cases h4 : m.nonce.val = 0 <;>
    simp [h1, h3, h4]

theorem consume_for_spend_result (m : Membership) (spend_n0 : BoundedNat (2^256)) (h : SpendClass m spend_n0) :
    consume_for_spend m spend_n0 = (m.tag, m.room) := by
  obtain ⟨h1, h3, h4⟩ := h
  unfold consume_for_spend
  simp [eq_dec, v8_0, v256_0, opt_eq_some, h1, h3, h4]

theorem consume_for_seal_returns_iff (m : Membership) (expected : SealContext) :
    consume_for_seal.aborts m expected = .NoAbort ↔ SealClass m expected := by
  unfold consume_for_seal.aborts SealClass
  simp only [eq_dec, v8_0, opt_eq_some, _root_.MoveOption.some.aborts, decide_eq_true_eq]
  by_cases h1 : m.role.val = 0 <;> by_cases h3 : m.seal_.vec = [expected] <;> simp [h1, h3]

theorem consume_for_seal_result (m : Membership) (expected : SealContext) (h : SealClass m expected) :
    consume_for_seal m expected = (m.tag, m.room) := by
  obtain ⟨h1, h3⟩ := h
  unfold consume_for_seal
  simp [eq_dec, v8_0, opt_eq_some, h1, h3]

theorem consume_for_keeper_returns_iff (m : Membership) (registry : _root_.Object.ID) :
    consume_for_keeper.aborts m registry = .NoAbort ↔ KeeperClass m registry := by
  unfold consume_for_keeper.aborts KeeperClass NoN0
  simp only [eq_dec, v8_1, v8_3, v256_0, _root_.MoveOption.is_none, _root_.MoveOption.is_none.aborts,
    _root_.MoveVector.is_empty, List.isEmpty_iff, decide_eq_true_eq, beq_iff_eq]
  by_cases h1 : m.role.val = 1 <;> by_cases h2 : m.domain.val = 3 <;> by_cases h5 : m.room = registry <;>
    by_cases h3 : m.n0.vec = [] <;> by_cases h4 : m.nonce.val = 0 <;> simp [h1, h2, h3, h4, h5]

theorem consume_for_keeper_result (m : Membership) (registry : _root_.Object.ID) (h : KeeperClass m registry) :
    consume_for_keeper m registry = m.tag := by
  obtain ⟨h1, h2, h5, h3, h4⟩ := h
  unfold NoN0 at h3
  unfold consume_for_keeper
  simp [eq_dec, v8_1, v8_3, v256_0, _root_.MoveOption.is_none, _root_.MoveVector.is_empty, h1, h2, h3, h4, h5]

theorem consume_for_keeper_read_returns_iff (m : Membership) (registry : _root_.Object.ID) :
    consume_for_keeper_read.aborts m registry = .NoAbort ↔ KeeperReadClass m registry := by
  unfold consume_for_keeper_read.aborts KeeperReadClass NoN0
  simp only [eq_dec, neq_dec, v8_1, v8_3, v256_0, _root_.MoveOption.is_none, _root_.MoveOption.is_none.aborts,
    _root_.MoveVector.is_empty, List.isEmpty_iff, decide_eq_true_eq, beq_iff_eq]
  by_cases h1 : m.role.val = 1 <;> by_cases h2 : m.domain.val = 3 <;> by_cases h5 : m.room = registry <;>
    by_cases h3 : m.n0.vec = [] <;> by_cases h4 : m.nonce.val = 0 <;> simp [h1, h2, h3, h4, h5]

/-- The one overlap among the six classes: every pass `consume` accepts, `consume_for_deposit` accepts. -/
theorem consume_class_in_deposit_class (m : Membership) (h : ConsumeClass m) : DepositClass m :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- A member pass (role 0) is in no keeper class and a keeper pass (role 1) is in no member class. -/
theorem member_not_keeper (m : Membership) (registry : _root_.Object.ID) (h : m.role.val = 0) :
    ¬ KeeperClass m registry ∧ ¬ KeeperReadClass m registry := by
  constructor <;> intro hk <;> have := hk.1 <;> omega

theorem keeper_mint_not_read (m : Membership) (r1 r2 : _root_.Object.ID) (h : KeeperClass m r1) :
    ¬ KeeperReadClass m r2 := fun hr => hr.2.2.2.2 h.2.2.2.2

theorem spend_not_deposit (m : Membership) (spend_n0 : BoundedNat (2^256)) (h : SpendClass m spend_n0) :
    ¬ DepositClass m := by
  intro hd
  have h1 := h.2.1
  have h2 : m.n0.vec = [] := hd.2.2
  rw [h2] at h1
  cases h1

/-- Every value the two mint functions return satisfies `Minted` (`Proofs.MembershipMint`): a seal context is
present exactly in domain 4, and `n0` exactly in domain 2. Under it the seal class is apart from the rest. -/
theorem seal_not_deposit (m : Membership) (expected : SealContext) (hinv : m.seal_.vec ≠ [] → m.domain.val = 4)
    (h : SealClass m expected) : ¬ DepositClass m := by
  intro hd
  have h4 : m.domain.val = 4 := hinv (by rw [h.2]; simp)
  exact hd.2.1 h4

theorem seal_not_spend (m : Membership) (expected : SealContext) (spend_n0 : BoundedNat (2^256))
    (hseal : m.seal_.vec ≠ [] → m.domain.val = 4) (hn0 : m.n0.vec ≠ [] → m.domain.val = 2)
    (h : SealClass m expected) : ¬ SpendClass m spend_n0 := by
  intro hs
  have h4 : m.domain.val = 4 := hseal (by rw [h.2]; simp)
  have h2 : m.domain.val = 2 := hn0 (by rw [hs.2.1]; simp)
  omega

end Proofs.MembershipPass
