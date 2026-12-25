module

public import CubicHP.ZeroPayment

/-! The past before a piece is represented by one bit, telling whether
the most recent nonempty target was a singleton. The loan position is
empty and does not enter the price. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan

def history (r : Row) (flag : Bool) : ℕ → Bool
  | 0 => flag
  | k+1 => if r.y k = 0 then history r flag k else decide (r.y k = 1)

def extra (r : Row) (flag : Bool) (b k : ℕ) :=
  3 ≤ r.y k ∧ b < k ∧ r.y (k-1) = 0 ∧ history r flag k ≠ true

instance (r : Row) (flag : Bool) (b k : ℕ) : Decidable (extra r flag b k) := by
  unfold extra
  infer_instance

def fee (r : Row) (flag : Bool) (b k : ℕ) :=
  3*min 2 (r.y k) + if extra r flag b k then 2 else 0

def fees (r : Row) (flag : Bool) (b n : ℕ) :=
  ∑ k ∈ Finset.range n, fee r flag b k

noncomputable section
open Suffix
open scoped Classical
variable {p : ℕ → Prop} {i n loan k j : ℕ}

theorem single_after (h : p j) : singleton p (j+1) ↔ singleton p j := by
  refine ⟨fun e => singleton_prev e h,?_⟩
  rintro ⟨m,l,x,y,t⟩
  refine ⟨m,by omega,x,y,?_⟩
  intro w a b
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ b) with e|rfl
  · exact t w a e
  exact h

theorem single_run (x : j+1 < n) (z : p j)
    (no : ∀ w, j < w → w < n → ¬p w) :
    singleton p n ↔ n = j+2 := by
  constructor
  · rintro ⟨w,l,_,u,b⟩
    have e : w = n-1 := by
      by_contra! g
      exact no (n-1) (by omega) (by omega) (b _ (by omega) (by omega))
    by_contra! c
    exact no (w-1) (by omega) (by omega) (u.resolve_left (by omega))
  · rintro rfl
    exact ⟨j+1,by omega,no _ (by omega) (by omega),Or.inr (by simpa using z),
      fun w a b => by omega⟩

namespace Small

theorem raw (a : Small p i n loan) : Small p i n 0 := ⟨a.piece,a.size,by decide⟩

theorem distance (a : Small p i n loan) (l : k < sites p i n) :
    slot p i n 0 (k+1) = slot p i n 0 k + 1 + amount p i n k := by
  have e := a.raw.gap id (Nat.zero_le k) (by omega)
  rw [← shifted_y a.raw id l,Nat.add_zero]
  exact e

theorem none_between (a : Small p i n loan) (l : k < sites p i n) :
    ∀ w, slot p i n 0 k < w → w < slot p i n 0 (k+1) → ¬p w := by
  have e := (a.raw.valid (k := k) (by omega))
  have z : tally p (slot p i n 0 (k+1)) = tally p i + (k+1) := by
    by_cases m : k+1 < sites p i n
    · exact (a.raw.valid (k := k+1) (by omega)).2.2.2
    rw [a.raw.last (by omega)]
    have := delta (p := p) a.piece.lt.le
    omega
  intro w b c h
  have := tally.before b e.2.2.1
  have := tally.before c h
  omega

theorem singleton_step (a : Small p i n loan) (l : k < sites p i n) :
    singleton p (slot p i n 0 (k+1)) ↔
    if amount p i n k = 0 then singleton p (slot p i n 0 k) else amount p i n k = 1 := by
  have h := (a.raw.valid (k := k) (by omega)).2.2.1
  have e := a.distance l
  split
  · rw [show slot p i n 0 (k+1) = slot p i n 0 k + 1 by omega,single_after h]
  · rw [single_run (by omega) h (a.none_between l)]
    omega

theorem wide (a : Small p i n loan) (l : k < sites p i n) :
    (i < slot p i n 0 k ∧ p (slot p i n 0 k - 1)) ↔
    (0 < k ∧ amount p i n (k-1) = 0) := by
  cases k with
  | zero => simp [a.raw.at_zero le_rfl]
  | succ k =>
    have b : k < sites p i n := by omega
    have e := a.distance b
    have d := a.raw.valid (k := k) (by omega)
    simp only [Nat.add_sub_cancel] at l ⊢
    constructor
    · intro z
      refine ⟨by omega,?_⟩
      by_contra! x
      exact a.none_between b _ (by omega) (by omega) z.2
    · rintro ⟨_,z⟩
      rw [show slot p i n 0 (k+1) = slot p i n 0 k + 1 by omega,Nat.add_sub_cancel]
      exact ⟨by omega,d.2.2.1⟩

theorem history_exact (a : Small p i n loan) (t : ℕ → ℕ) {flag : Bool}
    (f : flag = true ↔ singleton p i) (h : k ≤ sites p i n) :
    history (row p t i n loan) flag (k+loan) = true ↔ singleton p (slot p i n 0 k) := by
  induction k with
  | zero =>
    rw [Nat.zero_add,a.raw.at_zero le_rfl]
    rcases show loan = 0 ∨ loan = 1 by have := a.loan_le; omega with rfl|rfl
    · exact f
    · have u : (row p t i n 1).y 0 = 0 := by
        rw [Row.y,a.start t (by decide),a.start t (by decide)]
      simp [history,u,f]
  | succ k ih =>
    have l : k < sites p i n := h
    rw [Nat.succ_add,history,shifted_y a t l,a.singleton_step l]
    split <;> simp [ih l.le]

theorem fee_exact (a : Small p i n loan) (t : ℕ → ℕ) {flag : Bool}
    (f : flag = true ↔ singleton p i) (h : k < sites p i n) :
    fee (row p t i n loan) flag loan (k+loan) = priceAt p i n k := by
  have e : extra (row p t i n loan) flag loan (k+loan) ↔ bonus p i n k := by
    have u := a.wide h
    unfold extra bonus
    simp only [shifted_y a t h,ne_eq,a.history_exact t f h.le]
    by_cases z : k = 0
    · subst k
      simp [a.raw.at_zero le_rfl]
    rw [show k+loan-1 = k-1+loan by omega,shifted_y a t (by omega)]
    have : 0 < k := by omega
    have : loan < k+loan := by omega
    tauto
  unfold fee priceAt
  rw [shifted_y a t h]
  split_ifs <;> tauto

theorem fees_exact (a : Small p i n loan) (t : ℕ → ℕ) {flag : Bool}
    (f : flag = true ↔ singleton p i) (h : k ≤ sites p i n) :
    fees (row p t i n loan) flag loan (k+loan) = due p i n k := by
  induction k with
  | zero =>
    rcases show loan = 0 ∨ loan = 1 by have := a.loan_le; omega with rfl|rfl
    · simp [fees,due]
    · have u : (row p t i n 1).y 0 = 0 := by
        rw [Row.y,a.start t (by decide),a.start t (by decide)]
      simp [fees,due,fee,extra,u]
  | succ k ih =>
    rw [Nat.succ_add,fees,Finset.sum_range_succ,due_step,a.fee_exact t f h]
    exact congrArg (· + priceAt p i n k) (ih (by omega))

end Small
end
end CubicHP.Ratio.LocalPlan
