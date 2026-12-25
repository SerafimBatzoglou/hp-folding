module

public import SquareFold.WideArcFinish
public import SquareFold.DozenExtension

/-! Add the drawing for 12 matches to the preceding list. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Plans
structure WithDozens (p : Plans) : Prop extends WithWideArcs p where
  dozen : ∀ w c, DozenPrices (arms w c).1 (arms w c).2 (score c (p.middle w c))
end Plans

private theorem take_other {w : Word} {c : ℕ} {a b : Candidate} {z : ℤ}
    (h : z ≤ score c (b w c)) : z ≤ score c (combine a b w c) := by
  rw [combine,select_score]
  exact le_max_of_le_right h

private theorem take_first (w : Word) (c : ℕ) (a b : Candidate) :
    score c (a w c) ≤ score c (combine a b w c) := by
  rw [combine,select_score]
  exact le_max_left _ _

theorem dozen_exists :
    ∃ base draw restore peak extra more pair window half four five six seven eight nine ten : Candidate,
      ∀ (interval : (w : Word) → Fold w) (other : Candidate),
      (regroup interval base draw restore (combine peak (combine extra (combine more (combine pair
        (combine window (combine half (combine four (combine five (combine six (combine seven (combine eight (combine nine (combine ten other)))))))))))))).WithDozens := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,six,seven,eight,nine,g⟩ := wide_arc_exists
  let ten : Candidate := fun w c => (dozen_witness w c).choose
  refine ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,six,seven,eight,nine,ten,fun i o => ⟨g i _,?_⟩⟩
  intro w c rev low
  apply (dozen_witness w c).choose_spec rev
  refine lt_of_le_of_lt ?_ low
  change score c (ten w c) ≤
    score c (combine base (combine draw (combine restore (combine peak (combine extra (combine more
      (combine pair (combine window (combine half (combine four (combine five (combine six (combine seven (combine eight (combine nine (combine ten o))))))))))))))) w c)
  iterate 15 apply take_other
  exact take_first w c ten o

end SquareFold
