module

public import SquareFold.CountBridge

/-! Extend the family by two readings of the two-run construction.
Preserve every older payment when the new candidate wins. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

def SwingSearch (p : Candidate) : Prop :=
  ∀ w c, Swing.Prices (arms w c).1 (arms w c).2 (score c (p w c))

theorem swing_search : ∃ p : Candidate, SwingSearch p :=
  ⟨fun w c => (Swing.witness w c).choose,fun w c => (Swing.witness w c).choose_spec⟩

namespace Plans
structure WithSwing (p : Plans) : Prop extends WithMass p where
  swing : SwingSearch p.middle
end Plans

theorem swing_exists :
    ∃ base draw restore peak extra more pair : Candidate,
      ∀ (interval : (w : Word) → Fold w) (other : Candidate),
      (regroup interval base draw restore (combine peak (combine extra (combine more (combine pair other))))).WithSwing := by
  obtain ⟨base,draw,restore,peak,extra,more,g⟩ := mass_exists
  obtain ⟨pair,e⟩ := swing_search
  refine ⟨base,draw,restore,peak,extra,more,pair,fun i o => ⟨g i _,?_⟩⟩
  intro w c rev
  apply (e w c rev).raise
  change score c (pair w c) ≤
    score c (combine base (combine draw (combine restore (combine peak (combine extra (combine more (combine pair o)))))) w c)
  unfold combine
  rw [select_score,select_score,select_score,select_score,select_score,select_score,select_score]
  omega

end SquareFold
