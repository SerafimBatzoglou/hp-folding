module

public import SquareFold.CornerBridge

/-! Include the two readings of the four-interval comparison. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

def SlotSearch (p : Candidate) : Prop :=
  ∀ w c, Swing.SlotPrices (arms w c).1 (arms w c).2 (score c (p w c))

theorem slot_search : ∃ p : Candidate, SlotSearch p :=
  ⟨fun w c => (Swing.slot_witness w c).choose,fun w c => (Swing.slot_witness w c).choose_spec⟩

namespace Plans
structure WithSlots (p : Plans) : Prop extends WithSwing p where
  slot : SlotSearch p.middle
end Plans

theorem slot_exists :
    ∃ base draw restore peak extra more pair window : Candidate,
      ∀ (interval : (w : Word) → Fold w) (other : Candidate),
      (regroup interval base draw restore (combine peak (combine extra (combine more (combine pair (combine window other)))))).WithSlots := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,g⟩ := swing_exists
  obtain ⟨window,e⟩ := slot_search
  refine ⟨base,draw,restore,peak,extra,more,pair,window,fun i o => ⟨g i _,?_⟩⟩
  intro w c rev
  apply (e w c rev).raise
  change score c (window w c) ≤
    score c (combine base (combine draw (combine restore (combine peak (combine extra (combine more (combine pair (combine window o))))))) w c)
  unfold combine
  rw [select_score,select_score,select_score,select_score,select_score,select_score,select_score,select_score]
  omega

end SquareFold
