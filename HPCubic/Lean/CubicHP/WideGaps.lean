module

public import CubicHP.Coupled

/-! Charge two units for every wide gap into a mark. A short target
may provide them in advance. One incoming singleton bit is enough
to remember the only such debt across empty targets. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan

def wideAt (r : Row) (k : ℕ) := 3 ≤ r.y k ∧ r.y (k-1) < 3

instance (r : Row) (k : ℕ) : Decidable (wideAt r k) := by unfold wideAt; infer_instance

def wide (r : Row) (n : ℕ) := ∑ k ∈ Finset.range n, if wideAt r k then 1 else 0

def excess (r : Row) (flag : Bool) (b n : ℕ) := 3*r.mass n - fees r flag b n

def prepaid (r : Row) (flag : Bool) (k : ℕ) :=
  if history r flag k = true ∨ (0 < k ∧ r.y (k-1) = 2) then 2 else 0

variable {r : Row} {b : Fin 2} {flag : Bool} {i j k n : ℕ}

theorem wide_step (r : Row) (k : ℕ) :
    wide r (k+1) = wide r k + if wideAt r k then 1 else 0 :=
  Finset.sum_range_succ _ _

theorem marks_step (r : Row) (k : ℕ) :
    marks r (k+1) = marks r k + if 3 ≤ r.y k then 1 else 0 :=
  Finset.sum_range_succ _ _

theorem fees_step (r : Row) (flag : Bool) (b k : ℕ) :
    fees r flag b (k+1) = fees r flag b k + fee r flag b k :=
  Finset.sum_range_succ _ _

theorem marked_fee (g : 3 ≤ r.y k) (b : ℕ) (flag : Bool) :
    6 ≤ fee r flag b k ∧ fee r flag b k ≤ 8 := by unfold fee; split <;> omega

theorem plain_fee (g : r.y k < 3) (b : ℕ) (flag : Bool) :
    fee r flag b k = 3*r.y k := by
  have n : ¬extra r flag b k := fun h => g.not_ge h.1
  rw [fee,ite_eq_right n]
  omega

theorem prepaid_after (a : 3 ≤ r.y k) (flag : Bool) : prepaid r flag (k+1) = 0 := by
  simp [prepaid,history,show r.y k ≠ 0 by omega,show r.y k ≠ 1 by omega,
    show r.y k ≠ 2 by omega]

namespace Short

theorem mark_order (a : Short r b flag) (l : k < r.len) (g : 3 ≤ r.y k) : b.val < k := by
  have := a.capacity (k+1) l
  unfold Row.y at g
  omega

theorem pay_step (a : Short r b flag) (l : k < r.len) :
    6*(if 3 ≤ r.y k then 1 else 0) + 2*(if wideAt r k then 1 else 0) +
      prepaid r flag (k+1) ≤ fee r flag b.val k + prepaid r flag k := by
  by_cases h : 3 ≤ r.y k
  · rw [prepaid_after h,ite_eq_left h,Nat.add_zero]
    have := marked_fee h b.val flag
    have ord := a.mark_order l h
    by_cases w : wideAt r k
    · rw [ite_eq_left w]
      have prev := w.2
      by_cases p : LocalPlan.history r flag k = true ∨ (0 < k ∧ r.y (k-1) = 2)
      · rw [prepaid,ite_eq_left p]
        omega
      have none : LocalPlan.history r flag k ≠ true := fun e => p (Or.inl e)
      have z : r.y (k-1) = 0 := by
        by_contra! ne
        have y : r.y (k-1) = 1 := by omega
        have t := LocalPlan.history.eq_2 r flag (k-1)
        rw [show (k-1).succ = k by omega,y] at t
        exact none (by simpa using t)
      have x : extra r flag b.val k := ⟨h,ord,z,none⟩
      rw [fee,ite_eq_left x]
      omega
    · rw [ite_eq_right w]
      omega
  · have nw : ¬wideAt r k := fun w => h w.1
    rw [ite_eq_right h,ite_eq_right nw,plain_fee (by omega)]
    by_cases z : r.y k = 0
    · simp only [prepaid, LocalPlan.history,z,ite_true,Nat.add_sub_cancel]
      split_ifs <;> first | omega | tauto
    · unfold prepaid
      split_ifs <;> omega

theorem ledger (a : Short r b flag) (l : i ≤ n) (h : n ≤ r.len) :
    fees r flag b.val i + 6*marks r n + 2*wide r n + prepaid r flag n ≤
      fees r flag b.val n + 6*marks r i + 2*wide r i + prepaid r flag i := by
  induction n, l using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    have := ih (by omega)
    have := a.pay_step (k := n) h
    rw [fees_step,marks_step,wide_step]
    omega

theorem exact (a : Short r b flag) (l : k ≤ r.len) :
    excess r flag b.val k + fees r flag b.val k = 3*r.mass k := by
  have t : fees r flag b.val k ≤ 3*r.mass k := by
    induction k with
    | zero => simp [fees]
    | succ k ih =>
      have := ih (by omega)
      have := a.sorted k l
      rw [fees_step]
      by_cases g : 3 ≤ r.y k
      · have z := marked_fee g b.val flag
        unfold Row.y at z g
        omega
      · rw [plain_fee (by omega)]
        unfold Row.y
        omega
  exact Nat.sub_add_cancel t

theorem capacity_marks (a : Short r b flag) (l : k ≤ r.len) :
    excess r flag b.val k + 6*marks r k + 2*wide r k ≤ 3*(5*k/3) := by
  have prev := a.ledger (Nat.zero_le k) l
  simp only [wide,fees,marks,Finset.range_zero,Finset.sum_empty] at prev
  have prev' : 6*marks r k + 2*wide r k + prepaid r flag k ≤
      fees r flag b.val k + prepaid r flag 0 := by
    simpa only [marks,wide,fees,Nat.zero_add,Nat.add_zero,Nat.mul_zero] using prev
  have := a.capacity k l
  have := a.exact l
  have z : prepaid r flag 0 ≤ 2*b.val := by
    by_cases f : flag = true
    · rw [a.history f]
      unfold prepaid
      split <;> omega
    · simp [prepaid,LocalPlan.history,f]
  by_cases pos : k = 0
  · subst k
    simp [wide,marks,excess,a.start]
  have x : r.mass k + b.val ≤ 5*k/3 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
    omega
  omega

end Short
end CubicHP.Ratio.LocalPlan
