module

public import CubicHP.FourChoices

/-! The initial two price units. Either a nonempty target has
already supplied them, the first mark gets them itself, or the
extra site raises the capacity. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan

def marks (r : Row) (n : ℕ) := ∑ k ∈ Finset.range n, if 3 ≤ r.y k then 1 else 0

variable {r : Row} {b : Fin 2} {flag : Bool} {s : Fin 4} {i j : ℕ}

theorem Short.prefix_fees (h : Short r b flag) (l : i ≤ r.len) :
    6*marks r i ≤ fees r flag b.val i ∧
    (b.val = 0 → (r.mass i = 0 ∧ LocalPlan.history r flag i ≠ true) ∨
      6*marks r i+2 ≤ fees r flag b.val i) := by
  induction i with
  | zero =>
    simp [marks,fees,LocalPlan.history,h.start]
    intro x
    subst b
    cases flag with
    | false => rfl
    | true => exact False.elim (by have := h.history rfl; omega)
  | succ i ih =>
    obtain ⟨x,z⟩ := ih (by omega)
    have count : marks r (i+1) = marks r i + if 3 ≤ r.y i then 1 else 0 :=
      Finset.sum_range_succ _ _
    have due : fees r flag b.val (i+1) = fees r flag b.val i + fee r flag b.val i :=
      Finset.sum_range_succ _ _
    have base : 6*(if 3 ≤ r.y i then 1 else 0) ≤ fee r flag b.val i := by
      unfold fee
      split_ifs <;> omega
    rw [count,due]
    refine ⟨by omega,fun e => ?_⟩
    rcases z e with ⟨m,u⟩|paid
    · have y : r.y i = r.mass (i+1) := by rw [Row.y,m,Nat.sub_zero]
      by_cases a : r.y i = 0
      · left
        rw [LocalPlan.history,ite_eq_left a]
        exact ⟨by omega,u⟩
      right
      by_cases g : 3 ≤ r.y i
      · have cap := h.capacity (i+1) l
        have d : 0 < i := by omega
        have f : extra r flag b.val i := by
          refine ⟨g,by omega,?_,u⟩
          rw [Row.y,show i-1+1=i by omega,m,Nat.zero_sub]
        rw [fee,ite_eq_left f,ite_eq_left g]
        omega
      · rw [fee,ite_eq_right g]
        omega
    · right
      omega

theorem Failure.marked (a : Failure r b flag s) : 0 < marks r r.len := by
  obtain ⟨j,l,h⟩ := a.mark
  have z := Finset.single_le_sum (s := Finset.range r.len)
    (f := fun i => if 3 ≤ r.y i then 1 else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr l)
  rw [ite_eq_left h] at z
  exact z

theorem Failure.cost (a : Failure r b flag s) (l : j ≤ marks r r.len) :
    10*best r 0 s.val r.len + 6*j + 2 ≤ 3*(5*r.len/3) := by
  have cap := a.capacity r.len le_rfl
  have paid := a.unpaid
  have pos := a.positive
  have t := a.prefix_fees (i := r.len) le_rfl
  by_cases e : b.val = 0
  · rcases t.2 e with h|h <;> omega
  have := a.nonempty
  omega

end CubicHP.Ratio.LocalPlan
