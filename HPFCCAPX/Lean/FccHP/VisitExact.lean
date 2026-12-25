module

public import FccHP.VisitBonds

/-! Exact H and total site sets, including the two P tips. -/
@[expose] public section
namespace FccHP.Stack
open Route Letter
variable {m n q k M : ℕ} {L : Alphabet q k M} {b : Tag q} {V : Visit} {s t x : ℤ}

namespace Visit

def Present (V : Visit) {w : Word} (f : Fold w) :=
  V.black ⊆ f.black ∧ Paired f V.l V.a V.r V.y V.z

theorem Present.lift {u w : Word} {f : Fold u} {g : Fold w} (p : V.Present f)
    (h : f.Subwalk g) : V.Present g :=
  ⟨p.1.trans h.black, fun x l r ne => h.marks _ (p.2 x l r ne)⟩

theorem Present.sites {w : Word} {f : Fold w} (p : V.Present f) :
    V.sites ⊆ f.occupied := by
  intro u m
  rcases Finset.mem_union.mp m with m|m
  · exact f.black_subset_occupied (p.1 m)
  obtain ⟨v,h⟩ := f.mem_touched.mp (Paired.sub p.2 m)
  exact Fold.marked_occupied (f.marks_symm h)

namespace Fits
variable (e : V.Fits L b)
include e

theorem present : V.Present (V.place (L.visit b)) := by
  constructor
  · intro u h
    obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp m
    rcases lt_trichotomy x V.a with l|rfl|r
    · exact (e.before_mark lo l).1
    · exact e.mid_H
    · exact (e.after_mark hi r).1
  · intro x lo hi ne
    rcases ne.lt_or_gt with l|r
    · exact (e.before_mark lo l).2
    · exact (e.after_mark hi r).2

theorem black_eq : (V.place (L.visit b)).black = V.black := by
  symm
  apply Finset.eq_of_subset_of_card_le e.present.1
  rw [Fold.black, Finset.card_image_of_injective _ (Fold.unique _),
    L.visit_h,Visit.black,stripe_card,Int.card_Icc]
  have := e.left
  have := e.right
  omega

theorem sites_eq : (V.place (L.visit b)).occupied = V.sites := by
  symm
  apply Finset.eq_of_subset_of_card_le e.present.sites
  have le : V.l ≤ V.a := by have := e.left; omega
  have ge : V.a ≤ V.r := by have := e.right; omega
  have out : cart (V.a,V.y,V.z) ∈ V.black ∧ cart (V.a,V.y,V.z) ∉ V.marked := by
    refine ⟨Finset.mem_image.mpr ⟨V.a,Finset.mem_Icc.mpr ⟨le,ge⟩,rfl⟩,?_⟩
    intro m
    rcases Finset.mem_union.mp m with h|h <;>
      obtain ⟨x,h,eq⟩ := Finset.mem_image.mp h <;>
      exact (Finset.mem_erase.mp h).1 (congrArg Prod.fst (cart_inj eq))
  have inc : insert (cart (V.a,V.y,V.z)) V.marked ⊆ V.sites :=
    Finset.insert_subset (Finset.mem_union_left _ out.1) Finset.subset_union_right
  refine le_trans ?_ (Finset.card_le_card inc)
  rw [Fold.occupied,Finset.card_image_of_injective _ (Fold.unique _),Finset.card_univ,
    Fintype.card_fin,L.visit_length,Finset.card_insert_of_notMem out.2,Visit.marked]
  have hc := pairs_card (y := V.y) (z := V.z) le ge
  rw [stripe_card,Int.card_Icc] at hc
  have := e.left
  have := e.right
  omega

end Fits
end Visit
end FccHP.Stack
