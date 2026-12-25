module

public import HP3D.CompactCredits

/-! Account exactly for all 346 entries of the reference polynomial. Only the four quadratic losses remain negative in the new lower bound. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

namespace Credits

def buckets : List Group := [
  ⟨[29,33,315],18,[(4,315,[25]),(8,29,[311]),(8,315,[])]⟩,
  ⟨[29,41,325],18,[(4,315,[25]),(8,29,[311]),(8,315,[])]⟩,
  ⟨[29,41,326],18,[(4,315,[25]),(8,29,[311]),(8,315,[])]⟩,
  ⟨[29,315,319],18,[(8,315,[25]),(4,29,[311]),(8,29,[])]⟩,
  ⟨[30,43,328],24,[(4,315,[25]),(8,29,[311]),(12,315,[])]⟩,
  ⟨[39,315,327],18,[(8,315,[25]),(4,29,[311]),(8,29,[])]⟩,
  ⟨[40,315,327],18,[(8,315,[25]),(4,29,[311]),(8,29,[])]⟩,
  ⟨[42,316,329],24,[(8,315,[25]),(4,29,[311]),(12,29,[])]⟩,
  ⟨[29,316,319],10,[(4,29,[])]⟩,
  ⟨[39,316,327],10,[(4,29,[])]⟩,
  ⟨[40,316,327],10,[(4,29,[])]⟩,
  ⟨[30,33,315],10,[(4,315,[])]⟩,
  ⟨[30,41,325],10,[(4,315,[])]⟩,
  ⟨[30,41,326],10,[(4,315,[])]⟩]

def losses : List Row := [(-28,[24,311]),(-28,[25,310]),(-8,[28,311]),(-8,[25,314])]

def spare := reference.filter fun r =>
  decide (0 ≤ r.1) && !(buckets.any fun a => a.core == r.2)

def doubleRow (r : Row) : Row := (2*r.1,r.2)
def savings := buckets.map Group.reduced ++ spare.map doubleRow
def rebuilt := buckets.flatMap Group.rows ++ (losses++spare)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem checked :
    orderBy precedes rebuilt = reference ∧
    buckets.all Group.check ∧ savings.length=312 ∧
    savings.all (fun a => decide (0<a.1)) := by decide +kernel

theorem original (z : ℕ → ℝ) : evaluate z = sum z rebuilt := by
  unfold evaluate
  rw [← checked.1,((reorder _ _).map (term z)).sum_eq]
  rfl

theorem twice (z : ℕ → ℝ) (l : List Row) :
    sum z (l.map doubleRow) = 2*sum z l := by
  induction l with
  | nil => simp [sum]
  | cons a l ih =>
    simp only [List.map_cons,sum,List.sum_cons] at ih ⊢
    rw [ih,term,term,doubleRow,Int.cast_mul,Int.cast_ofNat]
    ring

theorem reduce {p : ArcId → ℝ} (h : Flow p) :
    2*sum (col p) losses + sum (col p) savings ≤ 2*evaluate (col p) := by
  rw [original,rebuilt,join,join,savings,join,twice]
  linarith only [reserve h buckets checked.2.1]

theorem positive {p : ArcId → ℝ} (h : Flow p) (a : Row) (m : a ∈ savings) :
    0 ≤ term (col p) a := by
  have t : 0<a.1 := of_decide_eq_true (List.all_eq_true.mp checked.2.2.2 a m)
  exact mul_nonneg (by exact_mod_cast t.le) (unit h _).1

def loss (z : ℕ → ℝ) :=
  7/2*(z 24*z 311+z 25*z 310)+(z 28*z 311+z 25*z 314)

theorem loss_eq (z : ℕ → ℝ) : sum z losses = -8*loss z := by
  norm_num [sum,losses,term,loss]
  ring

theorem lower {p : ArcId → ℝ} (h : Flow p) :
    7/2 + col p 2 - loss (col p) + sum (col p) savings / 16 ≤ score (col p) := by
  have t := reduce h
  rw [loss_eq] at t
  unfold score
  linarith only [t]

end Credits

end
end HP3D.Profile.Compact
