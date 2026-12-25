module

public import SquareFold.MixedPlans
public import SquareFold.DirectBoundary

/-! The last two interior tests can use any proved extension. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithMixed.final_paid (a : p.WithMixed)
    {reject : SquareFold.Middle.ChargeTest}
    (ext : Extension reject (arms w (entry i).1).1 (arms w (entry i).1).2
      (score (entry i).1 (p.middle w (entry i).1)) (entry i).2)
    (h : i = 0 ∨ i = 1)
    (ok : SquareFold.Middle.Direct.both (SquareFold.Middle.Sparse.band reject 0 64) i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  obtain ⟨out,test⟩ := SquareFold.Middle.Direct.chosen fit pop h ok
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
