module

public import HP3D.StripFlexAcross

/-! Outer interfaces of a three-level crossing may advertise the original first and last rows. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

def Enters (i a : ℕ) :=
  a<1490 ∧ (face a).x=(face i).x ∧ included (face i).E (face a).E

def Leaves (j a : ℕ) :=
  (face a).y=(face j).y ∧ (face j).n ≤ (face a).n ∧
    included (((face j).E &&& innerGrid) <<< (429*((face a).n-(face j).n)))
      ((face a).E &&& innerGrid)

variable {i j a b v : ℕ} {x : Bool} {u : Flags}

theorem sameEntrance (g : i<1490) : Enters i i := ⟨g,rfl,included_self _⟩

theorem sameExit (j : ℕ) : Leaves j j := by
  refine ⟨rfl,le_rfl,?_⟩
  rw [Nat.sub_self,mul_zero,Nat.shiftLeft_zero]
  exact included_self _

theorem across (h : Leaves i a) (g : Enters j b) :
    (face i).across (face j) ≤ (face a).across (face b) := by
  apply shift_contacts _ h.2.2
  rw [← Nat.shiftLeft_add,
    show 429*(face i).n+429*((face a).n-(face i).n)=429*(face a).n by have := h.2.1;omega]
  exact included_shift g.2.2 _

theorem route (h : Leaves i a) (g : Enters j b) (d : Burst.Join i j x v)
    (e : u≠[]) (f : x=true → u≠[false]) :
    (face a).legal (face b) u ∧ v ≤ (face a).across (face b) := by
  refine ⟨?_,d.2.2.2.2.trans (across h g)⟩
  unfold Panel.legal
  rw [h.1,g.2.1]
  have l := d.2.2.1
  refine ⟨l.1,e,fun w => f ?_⟩
  have := l.2.2 w
  cases x
  · contradiction
  rfl

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
