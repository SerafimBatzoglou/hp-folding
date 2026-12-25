module

public import HP3D.StripBurstCharge

/-! Pay one new request in the BURST table from a pending ordinary row or by retaining its suffix. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst
open Train

def Join (i j : ℕ) (x : Bool) (v : ℕ) :=
  i<1490 ∧ j<1490 ∧ (face i).legal (face j) [x] ∧
  (face i).meter+v ≤ 384 ∧ v ≤ (face i).across (face j)

variable {Z i j v : ℕ} {R : Train.Request} {u : Flags} {x y z b : Bool} {r s : ℤ}

theorem spend (a : R u i (credit x u i r))
    (h : u.length=(entry i).count) (l : u.length ≤ 27)
    (k : available i u 0) (g : Join i j x v)
    (d : s + bill10 x y z ≤ r + 200*(prepaid j + v)) :
    Rule 384 Z R x (cost x y z) b [] j (credit y [] j s) := by
  let c : Call := ⟨i,u,[x],0,v,k,by simp⟩
  have eq : c.amount=(face i).meter+v := by
    change (face i).meter+0+v=_
    omega
  obtain ⟨p,q,w,e,f⟩ := g
  have o : Dense.Ordinary 384 Z c j :=
    ⟨original p,original q,eq.le.trans e,l,by simp [c],w,f.trans (Nat.le_add_right ..)⟩
  refine Rule.spend a (.one o) ?_
  rw [eq]
  exact transition x y z h d

theorem wait (a : R u i (credit x u i r)) (d : s + bill10 x y z ≤ r) :
    Rule 384 Z R x (cost x y z) b (u++[x]) i (credit y (u++[x]) i s) := by
  apply Rule.wait a
  rw [pending]
  unfold credit
  omega

end Burst

end Detour.Library
end HP3D.Profile.Runs.Strip
