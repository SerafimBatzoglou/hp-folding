module

public import HP3D.StripBurstDeposit

/-! Only the length of a pending suffix needs to accompany a request in a shared record. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst

abbrev Debt := ℕ → Bool → ℕ → ℤ → Prop

/-- A suffix of the node history is specified by its age. -/
def interpret (t : Bool → List Shape) (h : Flags) (F : Debt) : Menu :=
  fun u i r => (∃ a, h=a++u) ∧
    ∃ p k s, (t p)[k]?=some s ∧ s.i=i ∧ F u.length p k r

def Waits (c : ℤ) (F G : Debt) :=
  ∀ a p j s, G (a+1) p j s → ∃ r, F a p j r ∧ s+c ≤ r

def Funds (t : Bool → List Shape) (h : Flags) (F G : Debt) (x y z : Bool) :=
  ∀ p j r b, G 0 p j r → (t p)[j]?=some b →
    ∃ (u : Flags) (k : ℕ) (v : ℤ) (s : Shape),
      (t (!p))[k]?=some s ∧ (∃ a, h=a++u) ∧ s.fits u ∧ F u.length (!p) k v ∧
      (Deposit.mk (!p) k u v).pays s b x (bill10 x y z) j r

theorem supplies {t : Bool → List Shape} {x y z : Bool} {h h' : Flags} {F G : Debt}
    (b : Book t) (e : ∃ a, h++[x]=a++h') (w : Waits (bill10 x y z) F G)
    (m : Funds t h F G x y z) :
    Supplies x y z (interpret t h F) (interpret t h' G) := by
  rintro u i r ⟨⟨l,rfl⟩,p,j,q,g,rfl,f⟩
  cases u using List.reverseRecOn with
  | nil =>
    obtain ⟨u,k,v,s,a,t',d,c,P⟩ := m p j r q f g
    refine .inr ⟨rfl,?_⟩
    have fg : (t (!(!p)))[j]?=some q := by simpa using g
    exact Deposit.served (d:=⟨!p,k,u,v⟩) b a fg d ⟨t',!p,k,s,a,rfl,c⟩ P
  | append_singleton u y =>
    obtain ⟨a,d⟩ := e
    rw [← List.append_assoc,← List.append_assoc] at d
    have u' := congrArg List.reverse d
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.cons.injEq] at u'
    have p' : h=a++l++u := by rw [u'.1] at d; exact List.append_cancel_right d
    obtain ⟨r',c,k⟩ := w u.length p j r (by simpa using f)
    exact .inl ⟨u,r',by rw [u'.1],⟨⟨a++l,p'⟩,p,j,q,g,rfl,c⟩,k⟩

end Burst

end Detour.Library
end HP3D.Profile.Runs.Strip
