module

public import SquareFold.DozenFinish
public import SquareFold.TightGeometry

/-! Add the drawing for 13 close matches to the preceding list. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Plans
structure WithTightTurns (p : Plans) : Prop extends WithDozens p where
  tightTurn : ∀ w c, TightPrices (arms w c).1 (arms w c).2 (score c (p.middle w c))
end Plans

private theorem take_other {w : Word} {c : ℕ} {a b : Candidate} {z : ℤ}
    (h : z ≤ score c (b w c)) : z ≤ score c (combine a b w c) := by
  rw [combine,select_score]
  exact le_max_of_le_right h

private theorem take_first (w : Word) (c : ℕ) (a b : Candidate) :
    score c (a w c) ≤ score c (combine a b w c) := by
  rw [combine,select_score]
  exact le_max_left _ _

theorem tight_turn_exists :
    ∃ base draw restore peak extra more pair window half four five six seven eight nine ten eleven : Candidate,
      ∀ (interval : (w : Word) → Fold w) (other : Candidate),
      (regroup interval base draw restore (combine peak (combine extra (combine more (combine pair
        (combine window (combine half (combine four (combine five (combine six (combine seven (combine eight (combine nine (combine ten (combine eleven other))))))))))))))).WithTightTurns := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,six,seven,eight,nine,ten,g⟩ := dozen_exists
  let eleven : Candidate := fun w c => (tight_witness w c).choose
  refine ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,six,seven,eight,nine,ten,eleven,fun i o => ⟨g i _,?_⟩⟩
  intro w c rev low
  apply (tight_witness w c).choose_spec rev
  refine lt_of_le_of_lt ?_ low
  change score c (eleven w c) ≤
    score c (combine base (combine draw (combine restore (combine peak (combine extra (combine more
      (combine pair (combine window (combine half (combine four (combine five (combine six (combine seven (combine eight (combine nine (combine ten (combine eleven o)))))))))))))))) w c)
  iterate 16 apply take_other
  exact take_first w c eleven o

end SquareFold
