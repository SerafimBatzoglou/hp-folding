module

public import SquareFold.SlotCases

/-! Include the two readings of the site split. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

def SiteSearch (p : Candidate) : Prop :=
  ∀ w c, SitePrices (arms w c).1 (arms w c).2 (score c (p w c))

theorem site_search : ∃ p : Candidate, SiteSearch p :=
  ⟨fun w c => (site_witness w c).choose,fun w c => (site_witness w c).choose_spec⟩

namespace Plans
structure WithSites (p : Plans) : Prop extends WithSlots p where
  site : SiteSearch p.middle
end Plans

theorem site_exists :
    ∃ base draw restore peak extra more pair window half : Candidate,
      ∀ (interval : (w : Word) → Fold w) (other : Candidate),
      (regroup interval base draw restore (combine peak (combine extra (combine more (combine pair (combine window (combine half other))))))).WithSites := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,g⟩ := slot_exists
  obtain ⟨half,e⟩ := site_search
  refine ⟨base,draw,restore,peak,extra,more,pair,window,half,fun i o => ⟨g i _,?_⟩⟩
  intro w c rev
  apply (e w c rev).raise
  change score c (half w c) ≤
    score c (combine base (combine draw (combine restore (combine peak (combine extra (combine more (combine pair (combine window (combine half o)))))))) w c)
  unfold combine
  rw [select_score,select_score,select_score,select_score,select_score,select_score,select_score,select_score,select_score]
  omega

end SquareFold
