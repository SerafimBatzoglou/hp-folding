module

public import SquareFold.MixedCases
public import SquareFold.MixedExtension
public import SquareFold.Shared64L

/-! Use the shared-excess test on one orientation at 64
and the stronger mixed test on the other. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle.Direct

theorem alternative {w : Word} {N L : ℤ} {P : ChargeTest → Prop}
    (fit : (entry 1).1 ≤ cap w) (pop : Populations w (entry 1).1 N L)
    (shared : P (sharedCut 23)) (mixed : P (mixCut 23))
    (right : inside (Sparse.band (mixCut 23) 0 64) 31 32 31 23 = true) :
    ∃ reject, P reject ∧
      outer (((entry 1).1-1:ℕ)/2:ℕ) N L (entry 1).2 = true ∧
      inside (Sparse.band reject 0 64) (((entry 1).1-1:ℕ)/2:ℕ) N L (entry 1).2 = true := by
  have sizes' := sizes fit
  simp only [Populations,sizes'.1,sizes'.2] at pop
  rcases pop with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,shared,side64L,SharedScan.left⟩
  exact ⟨_,mixed,side64R,right⟩

end Middle.Direct

namespace Plans
variable {p : Plans} {w : Word}

theorem WithMixed.at64 (a : p.WithMixed) (opp : Opposite)
    (right : SquareFold.Middle.Direct.inside (SquareFold.Middle.Sparse.band
      (SquareFold.Middle.mixCut 23) 0 64) 31 32 31 23 = true)
    (fit : (entry 1).1 ≤ cap w) :
    (entry 1).2 ≤ paid (p.middle w (entry 1).1) (selected w (entry 1).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds 1
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  obtain ⟨h,k⟩ := a.mixed w (entry 1).1
  obtain ⟨reject,ext,out,test⟩ := SquareFold.Middle.Direct.alternative
    (P := fun r => Extension r (arms w (entry 1).1).1 (arms w (entry 1).1).2
      (score (entry 1).1 (p.middle w (entry 1).1)) (entry 1).2) fit pop
    (shared_extension (W := 23) (a.links.six w _) (a.links.paired w _) h)
    (mixed_extension (W := 23) opp (a.links.six w _) (a.links.paired w _) h k) right
  have bound := comp.direct_score (reject := reject)
    (Or.inr (Or.inr (Or.inr ext))) (a.site w _) (a.returned.ranks w _)
    (a.returned.free w _) (a.returned.extra w _) (a.swing w _) ⟨a.mass w _,a.blocks w _⟩
    (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.priority w _) (a.both w _) (a.actual w _) (a.prior w _) out test
  unfold score at bound
  omega

end Plans
end SquareFold
