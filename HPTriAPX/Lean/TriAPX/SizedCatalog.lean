module
public import TriAPX.CellRoom

/-! Turn a level list of gate/test bits into a catalog. Apply the
spacing bounds to an actual released test in an arbitrary placement. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
open Slots
variable (P : Dimensions)

def catalog (count : Fin P.D.levels → ℕ) (gate : ∀ h, Fin (count h) → Bool) : P.D.Catalog where
  count := count
  radius h i := if gate h i then P.M else P.m
  large _ _ := by have := P.sizes; split <;> omega

variable {C : P.D.Catalog} (Z : C.Placement) (x : C.Id)
    (test : C.radius x.1 x.2 = P.m)

def release (t : C.radius x.1 x.2 = P.m) (rev : Bool) :=
  Z.replacement x P.layerFit.1 (P.layerFit.2.1.trans_eq t.symm) P.layerFit.2.2.1 rev

theorem releaseFits (rev : Bool) {z : Site} (v : (P.release Z x test rev).visits z) :
    20*|z.1-(Z.origin x).1| < P.step ∧ 2*|z.2-(Z.origin x).2| ≤ P.T ∧
    (z.2 = (Z.origin x).2 → z = (Z.path x rev).start ∨ z = (Z.path x rev).finish) := by
  have a := Z.replace_sites x P.layerFit.1 (P.layerFit.2.1.trans_eq test.symm)
    P.layerFit.2.2.1 rev v
  obtain ⟨u,y,t⟩ := a
  rw [test] at u
  change _ ≤ P.port + _ at u
  have := P.releaseRoom
  have := P.layerFit
  refine ⟨by omega,?_,t⟩
  rw [abs_eq_max_neg]
  split at y <;> omega

variable {A : Anchors P.frameScale} {I : A.Insert} (U : I.Disks C)

def floorData (run : I.Run P.n P.M P.T P.q)
    (early : ∀ x, U.first x + (C.text x).s ≤ run.cut) :
    U.FloorData P.n P.M P.m P.T P.q :=
  ⟨run,le_rfl,P.floorScale,P.root,early⟩

end TriAPX.Patch.Dimensions
