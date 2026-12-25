module

public import HP3D.StripFlexMove

/-! Convert logical row requests into all physical requests with the same advertised entrance. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

def amount (q : Plan) (x : Bool) (u : Flags) (i : ℕ) (r : ℤ) :=
  r - 200*(prepaid i + (u.length:ℤ)) - q.shift*Burst.marker x

def physical (q : Plan) (x : Bool) (F : Burst.Menu) : Burst.Menu :=
  fun u a r => ∃ i s, F u i s ∧ Enters i a ∧ r=amount q x u i s

def Offered (x : Bool) (price : ℤ) (F : Burst.Menu) (j : ℕ) (s : ℤ) :=
  ∃ u i h r d v, F u i r ∧ Move i h u x d ∧ Burst.Join h j x v ∧
    s+price ≤ r+200*(prepaid j+d+v)

def Advances (x : Bool) (price : ℤ) (F G : Burst.Menu) :=
  ∀ t j s, G t j s →
    (∃ u r, t=u++[x] ∧ F u j r ∧ s+price ≤ r) ∨ (t=[] ∧ Offered x price F j s)

variable {q : Plan} {x y z a b past : Bool} {F G R : Burst.Menu} {Z : ℕ}

theorem step (l : 27 ≤ Z) (h : Advances x (q.price x y z a b) F G)
    (e : ∀ u i r, physical q x F u i r → R u i r) :
    Progresses 1024 Z R (physical q y G) x (q.cost [x,y,z,a,b]) past := by
  rw [q.identity]
  rintro t j _ ⟨i,s,g,p,rfl⟩
  rcases h t i s g with ⟨u,r,rfl,c,d⟩|⟨rfl,u,k,m,r,d,v,c,o,w,f⟩
  · apply Rule.wait (e _ _ _ ⟨i,r,c,p,rfl⟩)
    simp only [amount,List.length_append,List.length_cons,List.length_nil,Nat.cast_add,
      Nat.cast_one,Nat.cast_zero]
    rw [mul_sub]
    omega
  obtain ⟨k',n,q',t,g'⟩ := o.paid w p l
  apply Rule.spend (e _ _ _ ⟨k,r,c,q',rfl⟩) t
  simp only [amount,List.length_nil,Nat.cast_zero]
  rw [mul_sub]
  omega

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
