module

public import HP3D.StripFlexSettlement

/-! Check the first and last interfaces and the prepaid gain of a three-level entry. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

instance (i a : ℕ) : Decidable (Enters i a) := by unfold Enters;infer_instance
instance (i a : ℕ) : Decidable (Leaves i a) := by unfold Leaves;infer_instance

structure Crossing where
  p : Bool
  src : ℕ
  dst : ℕ
  bonus : ℕ
  actual : Burst.Shape

namespace Crossing

def valid (t : Bool → List Burst.Shape) (c : Crossing) : Bool :=
  match (t c.p)[c.src]?,(t c.p)[c.dst]? with
  | some i,some j =>
    c.actual.checked &&
    decide (Enters i.i c.actual.i ∧ Leaves j.i c.actual.i ∧
      c.actual.base=i.base+c.bonus ∧ (face c.actual.i).meter ≤ 640)
  | _,_ => false

theorem sound {t : Bool → List Burst.Shape} {c : Crossing} {u : Flags}
    (a : Burst.Book t) (h : valid t c) (g : c.actual.fits u) (x : Bool) :
    ∃ i j, (t c.p)[c.src]?=some i ∧ (t c.p)[c.dst]?=some j ∧
      Move i.i j.i u x c.bonus := by
  unfold valid at h
  split at h
  · rename_i i j m n
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨e,k,b,d⟩ := h.2
    obtain ⟨l,f,w⟩ := Burst.Shape.valid h.1 g
    have r := Burst.Shape.normalize h.1
    have s := Burst.Shape.normalize (a.row m)
    have z : plainCost [x]=0 := rfl
    refine ⟨i,j,m,n,c.actual.i,0,u,[x],e,k,rfl,w,f,by simp,by simp,
      fun y => by simp [y],by omega,?_⟩
    unfold prepaid at r
    omega
  contradiction

end Crossing

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
