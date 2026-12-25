module

public import FccHP.StripeCount

/-! All positions except the central H are endpoints of a
within-visit HP edge. PP switches leave these marks intact. -/
@[expose] public section
namespace FccHP.Stack
open Route
variable {w : Word} {f : Fold w} {l a r y z x : ℤ}

def outer (a y z x : ℤ) := cart (x, if x<a then y-1 else y+1, z)

def pairs (l a r y z : ℤ) :=
  let J := (Finset.Icc l r).erase a
  J.image (fun x => cart (x,y,z)) ∪ J.image (outer a y z)

theorem outer_inj (a y z : ℤ) : Function.Injective (outer a y z) :=
  fun _ _ e => congrArg Prod.fst (cart_inj e)

theorem pairs_card (le : l ≤ a) (ge : a ≤ r) :
    (pairs l a r y z).card + 2 = 2*(stripe l r y z).card := by
  let J := (Finset.Icc l r).erase a
  have dis : Disjoint (J.image (fun x => cart (x,y,z))) (J.image (outer a y z)) := by
    apply Finset.disjoint_left.mpr
    intro u m n
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨t,_,eq⟩ := Finset.mem_image.mp n
    have E := cart_inj eq
    simp only [Prod.mk.injEq] at E
    split at E <;> omega
  have h := Finset.card_erase_add_one (Finset.mem_Icc.mpr ⟨le,ge⟩)
  unfold pairs
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (outer_inj _ _ _),
    Finset.card_image_of_injective _ (stripe_inj _ _),stripe_card]
  dsimp [J]
  omega

def Paired (f : Fold w) (l a r y z : ℤ) :=
  ∀ x, l ≤ x → x ≤ r → x ≠ a → outer a y z x ∈ f.marks (cart (x,y,z))

theorem Paired.sub (h : Paired f l a r y z) : pairs l a r y z ⊆ f.touched := by
  intro u m
  rw [f.mem_touched]
  rcases Finset.mem_union.mp m with m|m
  · obtain ⟨x,mem,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨ne,xx⟩ := Finset.mem_erase.mp mem
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp xx
    exact ⟨_,h x lo hi ne⟩
  obtain ⟨x,mem,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨ne,xx⟩ := Finset.mem_erase.mp mem
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp xx
  exact ⟨_,f.marks_symm (h x lo hi ne)⟩

theorem Full.cover (h : Full f l a r y z) :
    24*(stripe l r y z).card ≤ 2*(∑ u ∈ stripe l r y z, f.degree u) +
      3*(pairs l a r y z).card := by
  have := h.total
  have := h.before
  have := h.after
  have := pairs_card (y := y) (z := z) (l := l) (r := r) (a := a) (by omega) (by omega)
  omega

end FccHP.Stack
