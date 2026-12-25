module

public import SquareFold.FinalExtension
public import SquareFold.MixedInterior
public import SquareFold.TightFinish

/-! Both remaining numerical tests, with no extra geometric
conditions. The same plan pays all 292 requests. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle

def Last61 := Direct.both (Sparse.band (finalCut 22) 0 64) 0 = true

def Last64 := Direct.inside (Sparse.band (mixCut 23) 0 64) 31 32 31 23 = true

theorem last_two {i : Fin 292} (e : afterTight i = true) : i = 0 ∨ i = 1 := by
  have h : i.val ∈ ((List.finRange 292).filter afterTight).map Fin.val :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange i,e⟩)
  rw [tight_list] at h
  simp at h
  omega

end Middle

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithMixed.at61 (a : p.WithMixed) (ok : SquareFold.Middle.Last61)
    (fit : (entry 0).1 ≤ cap w) :
    (entry 0).2 ≤ paid (p.middle w (entry 0).1) (selected w (entry 0).1) := by
  obtain ⟨h,k⟩ := a.mixed w (entry 0).1
  exact a.final_paid (final_extension (a.links.six w _) (a.links.paired w _) h k)
    (Or.inl rfl) ok fit

theorem WithMixed.all_paid (a : p.WithMixed) (first : SquareFold.Middle.Last61)
    (second : SquareFold.Middle.Last64) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterTight i with
  | false => exact a.toWithTightTurns.earned e fit
  | true =>
    rcases SquareFold.Middle.last_two e with rfl|rfl
    · exact a.at61 first fit
    exact a.at64 opposite second fit

theorem WithMixed.complete_middle (a : p.WithMixed) (first : SquareFold.Middle.Last61)
    (second : SquareFold.Middle.Last64) : p.Middle :=
  fun _ _ fit _ => a.all_paid first second fit

end Plans
end SquareFold
