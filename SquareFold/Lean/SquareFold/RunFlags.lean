module

public import SquareFold.RunComparison

/-! A flag requires a mark on X with no incident edge in the
opposite direction. Count these before taking the larger reading. -/
@[expose] public section
namespace SquareFold

namespace Middle

def RunFlags (N L T b a q I G : ℤ) : Prop :=
  b < a → ∃ i z : ℤ, 0 ≤ z ∧ z ≤ i ∧ i ≤ q-I ∧ (i ≤ 2 ∨ i*(i-2) ≤ G) ∧
    2*(v L T b a-8*q-2*(N-a)) + expense (N-a) (L-b) (2*b-L) i z ≤ 0

end Middle

namespace Units
open SquareHP

theorem exposed_once (s t : Finset ℤ) :
    exposedTips s t ⊆ marks s (reflect (-1) t) \ otherMarks s (reflect (-1) t) := by
  intro x h
  obtain ⟨a,b,c⟩ := Finset.mem_filter.mp h
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp a).1,
    reflected.mpr (by rwa [show -1- -x=x-1 by omega])⟩,?_⟩
  intro m
  have := reflected.mp (Finset.mem_filter.mp m).2
  exact c (by rwa [show x+1= -1-(-x-2) by omega])

theorem exposed_bound {w : Word} (s t : Finset (Idx w)) (r : Bool) :
    ((exposedTips (X r s) (X r t)).card:ℤ) ≤ most s t - twiceCount s t := by
  have n := Finset.card_le_card (exposed_once (X r s) (X r t))
  rw [one_direction] at n
  have y : population s t r ≤ most s t := by
    cases r
    · exact le_max_left _ _
    exact le_max_right _ _
  have a := twice_eq s t r
  simp only [matrix,Y] at a
  omega

end Units

namespace Prior
open SquareHP Alignment SquareFold.Units

theorem run_flags {w : Word} {A B : Finset (Idx w)} {v W : ℤ}
    (s : Sides A B) (d : Disjoint A B) (low : v < W)
    (a : ∀ h : units B < units A, Paid d h (fun _ => rule d h) v) :
    Middle.RunFlags A.card B.card (2*W-1) (units B) (units A)
      (most A B) (twiceCount A B) (highCost A B) := by
  intro b
  have h : units B < units A := by omega
  let i := countFlags d h false
  let j := countFlags d h true
  refine ⟨max i j,min i j,le_min (count_nonneg d h _) (count_nonneg d h _),
    (min_le_left _ _).trans (le_max_left _ _),?_,?_,?_⟩
  · exact max_le ((flag_tips s d h false).trans (exposed_bound _ _ _))
      ((flag_tips s d h true).trans (exposed_bound _ _ _))
  · by_cases sm : max i j ≤ 2
    · exact Or.inl sm
    right
    rcases le_total i j with e|e
    · rw [max_eq_right e]
      exact le_max_of_le_right (tight_cost s d h true (show 2 < j by omega))
    rw [max_eq_left e]
    exact le_max_of_le_left (tight_cost s d h false (show 2 < i by omega))
  have z := (counts d h s).directed (a h)
  have mono := mul_le_mul_of_nonneg_right (show 2*v+1 ≤ 2*W-1 by omega)
    (show 0 ≤ (units A:ℤ) by omega)
  dsimp only [directedCost,Middle.v,i,j] at z ⊢
  linarith only [z,mono,total_most A B]

end Prior
end SquareFold
