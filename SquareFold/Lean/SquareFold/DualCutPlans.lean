module

public import SquareFold.SiteCases

/-! Include the two readings of the four intervals at score 29. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

def DualCutSearch (p : Candidate) : Prop :=
  ∀ w c, Swing.CapPrices (arms w c).1 (arms w c).2 (score c (p w c))

theorem dual_cut_search : ∃ p : Candidate, DualCutSearch p :=
  ⟨fun w c => (Swing.cap_witness w c).choose,fun w c => (Swing.cap_witness w c).choose_spec⟩

namespace Plans
structure WithDualCuts (p : Plans) : Prop extends WithSites p where
  dualCut : DualCutSearch p.middle
end Plans

theorem dual_cut_exists :
    ∃ base draw restore peak extra more pair window half four : Candidate,
      ∀ (interval : (w : Word) → Fold w) (other : Candidate),
      (regroup interval base draw restore (combine peak (combine extra (combine more (combine pair (combine window (combine half (combine four other)))))))).WithDualCuts := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,g⟩ := site_exists
  obtain ⟨four,e⟩ := dual_cut_search
  refine ⟨base,draw,restore,peak,extra,more,pair,window,half,four,fun i o => ⟨g i _,?_⟩⟩
  intro w c rev
  apply (e w c rev).raise
  change score c (four w c) ≤
    score c (combine base (combine draw (combine restore (combine peak (combine extra (combine more (combine pair (combine window (combine half (combine four o))))))))) w c)
  unfold combine
  rw [select_score,select_score,select_score,select_score,select_score,select_score,select_score,select_score,select_score,select_score]
  omega

end SquareFold
