module

public import SquareFold.LinkCases
public import SquareFold.SingleExtension

/-! Add the short-rank drawing to the preceding list. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Plans
structure WithSingles (p : Plans) : Prop extends WithLinks p where
  shortRanks : ∀ w c, Swing.ShortRanksPrices (arms w c).1 (arms w c).2 (score c (p.middle w c))
end Plans

private theorem take_other {w : Word} {c : ℕ} {a b : Candidate} {z : ℤ}
    (h : z ≤ score c (b w c)) : z ≤ score c (combine a b w c) := by
  rw [combine,select_score]
  exact le_max_of_le_right h

private theorem take_first (w : Word) (c : ℕ) (a b : Candidate) :
    score c (a w c) ≤ score c (combine a b w c) := by
  rw [combine,select_score]
  exact le_max_left _ _

theorem single_exists :
    ∃ base draw restore peak extra more pair window half four five six seven : Candidate,
      ∀ (interval : (w : Word) → Fold w) (other : Candidate),
      (regroup interval base draw restore (combine peak (combine extra (combine more (combine pair
        (combine window (combine half (combine four (combine five (combine six (combine seven other))))))))))).WithSingles := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,six,g⟩ := link_exists
  let seven : Candidate := fun w c => (Swing.short_rank_witness w c).choose
  refine ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,six,seven,fun i o => ⟨g i _,?_⟩⟩
  intro w c rev
  apply ((Swing.short_rank_witness w c).choose_spec rev).raise
  change score c (seven w c) ≤
    score c (combine base (combine draw (combine restore (combine peak (combine extra (combine more
      (combine pair (combine window (combine half (combine four (combine five (combine six (combine seven o)))))))))))) w c)
  iterate 12 apply take_other
  exact take_first w c seven o

end SquareFold
