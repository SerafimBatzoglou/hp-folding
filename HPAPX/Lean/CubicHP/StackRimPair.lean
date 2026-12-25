module

public import CubicHP.StackPatchPlace

/-! Compute endpoints without any algorithm for the proof of coverage supplied to the graph. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Patches

open Patch
variable {p n : ℕ} {S : System p n} (C : Covered S) {f : Patch.Table}

theorem inside (ok : Legal f) (t : Fin p) (i : Fin 27) :
    Patch.pair C f (number (.inl (t,i))) = Patch.ends S t f (inner i) := by
  simpa only [edge,place_in] using pair_edge C ok t (inner i)

theorem outside (ok : Legal f) (a b : Fin 6)
    (eq : f (rim a) = (boundary a,boundary b)) (same : part b = part a) (v : Fin n) :
    Patch.pair C f (number (.inr (part a,v,bit a))) =
      ((number (p := p) (d := 6) (.inr (part a,v,bit a))).val,
        (number (p := p) (d := 6) (.inr (part b,v,bit b))).val) := by
  let t := C.owner (part a) v
  have h : S t (part a) = v := C.covers _ _
  have hit : edge S t (rim a) = number (.inr (part a,v,bit a)) := by
    change number (place S 27 t (outer 27 a)) = _
    rw [place_out,port,h]
  rw [← hit,pair_edge C ok,Patch.ends,eq]
  change ((number (place S 6 t (outer 6 a))).val,(number (place S 6 t (outer 6 b))).val) = _
  rw [place_out,place_out,port,port,same,h]

theorem independent {C' : Covered S} (ok : Legal f) :
    Patch.pair C f = Patch.pair C' f := by
  funext i
  obtain ⟨t,j,rfl⟩ := edge_cover C i
  rw [pair_edge C ok,pair_edge C' ok]

end CubicHP.Machine.Stack.Patches
