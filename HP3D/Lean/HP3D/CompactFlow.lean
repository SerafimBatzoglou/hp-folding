module

public import HP3D.TrimCheck

/-! Push unit circulations through the trim. Strictly ranked arcs cannot carry flow, since the weighted differences telescope. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Compact
open Local.Batch.Quotient
open Local.Batch.Quotient.Trim

abbrev VertexId := Trim.Node
abbrev ArcId := Trim.Edge

def src (j : ArcId) := node (graph.tail (restore j))
def dst (j : ArcId) := node (graph.head (restore j))
def bit (k : ℕ) (j : ArcId) := charge k (restore j)
def col (p : ArcId → ℝ) (k : ℕ) :=
  ∑ j, p j * if bit k j then 1 else 0

structure Flow (p : ArcId → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ p j
  mass : ∑ j, p j = 1
  balance : ∀ φ : VertexId → ℝ, ∑ j, p j * (φ (dst j) - φ (src j)) = 0

def push (p : Lift → ℝ) (j : ArcId) := ∑ a, if Trim.code a = j then p a else 0

private theorem vanishes {α : Type} [Fintype α] (f : α → ℝ) (m : ∀ t, 0 ≤ f t)
    (s : ∑ t, f t = 0) (a : α) : f a = 0 :=
  (sum_eq_zero_iff_of_nonneg (s:=univ) (f:=f) (fun t _ => m t)).mp s a (mem_univ a)

variable {p : Lift → ℝ} (h : Circulation graph p)
include h

theorem support (a : Lift) : p a = 0 ∨ restore (Trim.code a) = a := by
  let d := fun t => (rank (graph.head t) : ℝ) - rank (graph.tail t)
  have m (t : Lift) : 0 ≤ p t * d t := by
    apply mul_nonneg (h.nonneg t)
    apply sub_nonneg.mpr
    exact Nat.cast_le.mpr ((valid t).elim le_of_lt (fun r => le_of_eq r.1))
  have s : ∑ t, p t * d t = 0 := h.balance (fun w => rank w)
  have r := vanishes (fun t => p t * d t) m s a
  rcases valid a with v|v
  · exact .inl ((mul_eq_zero.mp r).resolve_right (ne_of_gt (sub_pos.mpr (Nat.cast_lt.mpr v))))
  exact .inr v.2

theorem integrate (f : Lift → ℝ) :
    ∑ j, push p j * f (restore j) = ∑ a, p a * f a := by
  simp only [push,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp only [sum_ite_eq,mem_univ,ite_true]
  rcases support h a with v|v <;> simp [v]

theorem projected : Flow (push p) where
  nonneg j := sum_nonneg (fun a _ => by split; exact h.nonneg a; exact le_rfl)
  mass := by simpa only [mul_one,h.mass] using integrate h (fun _ => 1)
  balance φ := (integrate h (fun a => φ (node (graph.head a)) - φ (node (graph.tail a)))).trans
    (h.balance (fun t => φ (node t)))

theorem preserved : col (push p) = stats p := by
  funext k
  exact integrate h (fun a => if charge k a then 1 else 0)

omit h in
theorem dual {w : ArcId → ℝ} (v : Flow w) (f : ArcId → ℝ) (φ : VertexId → ℝ) (b : ℝ)
    (ok : ∀ j, b + φ (dst j) - φ (src j) ≤ f j) : b ≤ ∑ j, w j * f j := by
  calc
    b = (∑ j, w j)*b + (∑ j, w j * (φ (dst j) - φ (src j))) := by
      rw [v.mass,v.balance,one_mul,add_zero]
    _ ≤ _ := by
      rw [sum_mul,← sum_add_distrib]
      apply sum_le_sum
      intro j _
      rw [← mul_add,← add_sub_assoc]
      exact mul_le_mul_of_nonneg_left (ok j) (v.nonneg j)

end Compact
end
end HP3D.Profile
