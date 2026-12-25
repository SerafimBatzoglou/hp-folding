module

public import SquareFold.PriorGains
public import SquareFold.SpacedMarks

/-! A short mark on either side forces a long first mark opposite.
Reserve that mark against the linear loss at an opening. -/
@[expose] public section
namespace SquareFold.Middle.Matrix

theorem flag_rectangle {q v : ℤ} (p : Matrix q) (nf : p.n ≤ p.f) (mg : p.m ≤ p.g)
    (lo : 1 ≤ v) (x : v ≤ q-p.f-p.c) (y : v ≤ q-p.g-p.d) :
    v*(v-2) ≤ p.credit := by
  have := p.forceX
  have := p.forceY
  have := p.sizeX
  have := p.sizeY
  have := p.hd
  have cx : 0 ≤ p.c*(q-p.g-p.j-1) := by
    rcases p.hc.eq_or_lt with h|h
    · rw [← h,zero_mul]
    exact mul_nonneg p.hc (by omega)
  have dy : 0 ≤ p.d*(q-p.f-p.c-p.i-1) := by
    rcases p.hd.eq_or_lt with h|h
    · rw [← h,zero_mul]
    exact mul_nonneg p.hd (by omega)
  have rect := mul_le_mul (show v-1 ≤ q-p.f-p.c-1 by omega)
    (show v-1 ≤ q-p.g-p.d-1 by omega) (by omega) (by omega)
  have m := le_max_left p.main p.alternative
  have e := le_max_left (0:ℤ)
    (p.f*p.g+p.second-p.firstFirst-min p.stops (min (p.f-p.n) (p.g-p.m)))
  have k : 0 ≤ p.singles := by unfold singles; omega
  unfold credit
  unfold main at m ⊢
  linarith only [rect,cx,dy,m,e,k,p.hz]

end SquareFold.Middle.Matrix

namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle

def Tight (N L T b a u G H : ℤ) : Prop :=
  b < a → ∃ i z : ℤ, 0 ≤ z ∧ z ≤ i ∧ (i ≤ 2 ∨ i*(i-2) ≤ max G H) ∧
    2*(v L T b a-4*u-2*(N-a)) + expense (N-a) (L-b) (2*b-L) i z ≤ 0

end Middle

namespace Prior
open Alignment

variable {w : Word} {A B : Finset (Idx w)} {v : ℤ}

theorem tight_cost (s : Sides A B) (d : Disjoint A B) (h : units B < units A) (rev : Bool)
    (lo : 2 < countFlags d h rev) :
    countFlags d h rev * (countFlags d h rev - 2) ≤ cost A B rev := by
  have e := flag_tips s d h rev
  obtain ⟨x,y⟩ := flag_caps (Finset.Subset.refl (exposedTips (X rev A) (X rev B)))
  refine (matrix (X rev A) (Y rev B)).flag_rectangle ?_ ?_ (by omega) ?_ ?_
  · exact Int.ofNat_le.mpr (long_le _ _)
  · exact Int.ofNat_le.mpr (long_le _ _)
  · simp only [matrix,Y]
    omega
  simp only [matrix,Y]
  omega

theorem tight_of_paid (s : Sides A B) (d : Disjoint A B)
    (a : ∀ h : units B < units A, Paid d h (fun _ => rule d h) v) :
    Middle.Tight A.card B.card (2*v+1) (units B) (units A) (edges A B).card
      (cost A B false) (cost A B true) := by
  intro b
  have h : units B < units A := by omega
  let i := countFlags d h false
  let j := countFlags d h true
  refine ⟨max i j,min i j,le_min (count_nonneg d h _) (count_nonneg d h _),
    (min_le_left _ _).trans (le_max_left _ _),?_,(counts d h s).directed (a h)⟩
  by_cases sm : max i j ≤ 2
  · exact Or.inl sm
  right
  rcases le_total i j with e|e
  · rw [max_eq_right e]
    exact le_max_of_le_right (tight_cost s d h true (show 2 < j by omega))
  rw [max_eq_left e]
  exact le_max_of_le_left (tight_cost s d h false (show 2 < i by omega))

end Prior
end SquareFold
