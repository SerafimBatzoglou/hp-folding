module

public import HP3D.StripBurstStep

/-! Translate a list of raw requests and two kinds of supporting witnesses into a physical one-position transfer. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst
open Train

abbrev Menu := Train.Request

def real (x : Bool) (F : Menu) : Menu :=
  fun w i r => ∃ s, F w i s ∧ r=credit x w i s

def Supplies (x y z : Bool) (F G : Menu) :=
  ∀ t j s, G t j s →
    (∃ u r, t=u++[x] ∧ F u j r ∧ s+bill10 x y z ≤ r) ∨
    (t=[] ∧ ∃ u i r v, F u i r ∧ u.length=(entry i).count ∧ u.length ≤ 27 ∧
      available i u 0 ∧ Join i j x v ∧ s+bill10 x y z ≤ r+200*(prepaid j + v))

theorem Supplies.step {x y z a b past : Bool} {Z : ℕ} {F G : Menu}
    (h : Supplies x y z F G) {R : Menu}
    (e : ∀ w i r, real x F w i r → R w i r) :
    Progresses 384 Z R (real y G) x ((Affine.invoice 3).localCost [x,y,z,a,b]) past := by
  rw [invoice]
  rintro t j _ ⟨s,g,rfl⟩
  rcases h _ _ _ g with ⟨u,r,rfl,f,d⟩|⟨rfl,u,i,r,v,f,k,l,m,p,d⟩
  · exact wait (e _ _ _ ⟨r,f,rfl⟩) d
  exact spend (e _ _ _ ⟨r,f,rfl⟩) k l m p d

end Burst

end Detour.Library
end HP3D.Profile.Runs.Strip
