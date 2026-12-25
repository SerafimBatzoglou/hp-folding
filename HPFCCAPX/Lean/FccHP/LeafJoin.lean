module

public import FccHP.Subtree

/-! Flatten a child/descendant address while preserving the site,
encoded symbol, and recovery of the entire absolute address. -/
@[expose] public section
namespace FccHP.Coding
open Alphabet
variable {r s t h i : ℕ}
variable {α β : Type} {D : ℕ} {X : Finset α} {name : α → β}
  {sym : α → Symbol r h} {gen : Rules r}
variable [DecidableEq α] [DecidableEq β]

def flatten (a : (α × Port r i) × Address r i) : α × Address r (i+1) :=
  (a.1.1,join a.1.2 a.2)

omit [DecidableEq α] in
theorem flatten_inj : Function.Injective (flatten (α := α) (r := r) (i := i)) := by
  rintro ⟨⟨x,j⟩,a⟩ ⟨⟨y,k⟩,b⟩ eq
  obtain ⟨rfl,e⟩ := Prod.mk.inj eq
  obtain ⟨rfl,rfl⟩ := join_inj e
  rfl

def Leaves (gen : Rules r) (p : Positions α r h) (sym : α → Symbol r h) (name : α → β)
    (A : Finset (α × Address r h)) :=
  DistinctNearby A (fun a => p.site a.1 a.2) (fun a => emit gen h (sym a.1) a.2)
    (key name) (scale r 0)

omit [DecidableEq β] in
theorem Leaves.join {sym : α → Symbol r (i+1)} {p : Positions α r (i+1)}
    {A : Finset ((α × Port r i) × Address r i)}
    (h : Leaves gen p.children (gen i ∘ key sym) (key name) A) :
    Leaves gen p sym name (A.image flatten) := by
  intro a ha b hb near eq
  obtain ⟨⟨⟨u,j⟩,x⟩,m,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨⟨⟨v,k⟩,y⟩,n,rfl⟩ := Finset.mem_image.mp hb
  simp only [flatten,emit_join] at eq
  have same := h _ m _ n near eq
  obtain ⟨e,rfl⟩ := Prod.mk.inj same
  obtain ⟨s,rfl⟩ := Prod.mk.inj e
  exact Prod.ext s rfl

omit [DecidableEq β] in
theorem flatten_sub {Y : Finset (α × Port r i)} {A : Finset ((α × Port r i) × Address r i)}
    (sub : Y ⊆ ports X (Port r i)) (a : A ⊆ ports Y (Address r i)) :
    A.image flatten ⊆ ports X (Address r (i+1)) := by
  intro b hb
  obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp hb
  exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp
    (sub (Finset.mem_product.mp (a m)).1)).1,Finset.mem_univ _⟩

end FccHP.Coding
