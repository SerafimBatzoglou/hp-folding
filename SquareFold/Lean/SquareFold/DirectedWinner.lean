module

public import SquareFold.DirectedChoice

/-! One directed candidate per request is enough. The unproved
drawing obligation concerns actual selected H-H contacts of the
chosen draft. The other families may improve the comparison. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Alignment

def winningList (w : Word) (c : ℕ) :=
  let r := arms w c
  if h : units r.2 < units r.1 then proposal (arms_disjoint w c) h else []

theorem winningList_ok (w : Word) (c : ℕ) :
    Drawable (Sites.period w) (winningList w c) ∧
      ∀ m ∈ winningList w c, Origin (arms w c).1 (arms w c).2 m := by
  unfold winningList
  dsimp only
  split
  · exact proposal_ok _ _ (arm_sides w c)
  exact ⟨⟨by simp,by simp,.nil,.nil,by simp⟩,by simp⟩

theorem winningList_covers (w : Word) (c : ℕ)
    (h : units (arms w c).2 < units (arms w c).1)
    {k : ℕ} (b : k < units (arms w c).1) (i : Bool) :
    bill (Sites.period w) (drawnList (arms_disjoint w c) h true k i) ≤
      bill (Sites.period w) (winningList w c) := by
  simp only [winningList,dite_eq_left h]
  exact proposal_max _ _ b i

end Alignment

open Alignment

def PaysWinner (draw : Candidate) :=
  ∀ w c, let price := bill (Sites.period w) (winningList w c)
         5 < price → price ≤ 2*(paid (draw w c) (selected w c):ℤ)+1

theorem compare_draw (draw : Candidate) (w : Word) (c : ℕ)
    (base other : Candidate) :
    score c (draw w c) ≤ score c (combine base (combine draw other) w c) := by
  unfold combine
  rw [select_score,select_score]
  exact le_max_of_le_right (le_max_left _ _)

namespace Plans
variable {base draw other : Candidate} {interval : (w : Word) → Fold w}

theorem Request.covers_candidate {w : Word} {c : ℕ} {f : Fold w} {e : Bool}
    (r : (combinedPlans interval base (combine draw other)).Request c f e) : score c (draw w c) ≤ score c f := by
  cases r with
  | mid i _ w _ _ => exact compare_draw draw w _ _ _
  | large w _ => exact compare_draw draw w _ _ _

theorem scores_of_winner (g : PaysWinner draw) :
    (combinedPlans interval base (combine draw other)).DirectedScores := by
  intro w c f e q r h
  refine ⟨true,?_⟩
  intro k b i t v
  have l : t ≤ bill (Sites.period w) (winningList w c) := winningList_covers w c h.1 b i
  have p := g w c (v.trans_le l)
  have a := q.covers_candidate
  unfold score at a
  change t ≤ _
  unfold score
  omega

end Plans
end SquareFold
