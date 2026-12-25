module

public import FccHP.Address

/-! The geometry inherited by the children is a restriction of
the same locations. Port concatenation preserves absolute index differences. -/
@[expose] public section
namespace FccHP.Coding
open Alphabet
variable {r s t h i : ℕ}
variable {α β : Type} {D : ℕ} {X : Finset α} {name : α → β}
  {sym : α → Symbol r h} {gen : Rules r}

structure Positions (α : Type) (r h : ℕ) where
  site : α → Address r h → Site
  bit : α → Bool
  unique : Function.Injective (fun x : α × Address r h => (site x.1 x.2,bit x.1))
  localize : ∀ u (a b : Address r h) n, a.val ≤ b.val → b.val ≤ a.val+n →
    site u b ∈ box (radius (r^4)*n) (site u a)

namespace Positions

def origin (p : Positions α r h) (u : α) := p.site u (first r h)

theorem record (p : Positions α r h) :
    Function.Injective (fun i => (p.origin i,p.bit i)) := by
  intro i j e
  exact (Prod.mk.inj (p.unique (a₁ := (i,first r h)) (a₂ := (j,first r h)) e)).1

def children (p : Positions α r (i+1)) : Positions (α × Port r i) r i where
  site x z := p.site x.1 (join x.2 z)
  bit x := p.bit x.1
  unique := by
    rintro ⟨⟨u,a⟩,x⟩ ⟨⟨v,b⟩,y⟩ e
    obtain ⟨rfl,eq⟩ := Prod.mk.inj (p.unique (a₁ := (u,join a x)) (a₂ := (v,join b y)) e)
    obtain ⟨rfl,rfl⟩ := join_inj eq
    rfl
  localize := by
    rintro ⟨u,j⟩ a b n low high
    apply p.localize u _ _ n
    · exact Nat.add_le_add_right low _
    · change b.val+packets r i*j.val ≤ a.val+packets r i*j.val+n
      omega

theorem reach (p : Positions α r (i+1)) (u : α × Port r i) :
    p.children.origin u ∈ box (radius (r^4)*packets r (i+1)) (p.origin u.1) :=
  p.localize _ (first r (i+1)) (join u.2 (first r i)) _ (Nat.zero_le _)
    (by have := (join u.2 (first r i)).isLt; omega)

end Positions
end FccHP.Coding
