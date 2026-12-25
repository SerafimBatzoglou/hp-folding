module
public import TriAPX.StripEdges

/-! A lower bound obtained by exhibiting disjoint two-row strips in
the H sites of an actual fold, with independent directions per strip. -/
@[expose] public section
namespace TriAPX
open Finset
variable {w : Word} {α : Type} {f : Fold w}

structure Strips (f : Fold w) (label : α → ℕ) (kept : Finset α) where
  place : α → Site → Site
  unique : ∀ a ∈ kept, Function.Injective (place a)
  step : ∀ a ∈ kept, ∀ x y, Adj x y → Adj (place a x) (place a y)
  filled : ∀ a ∈ kept, ∀ z, Strip.onRows (label a) z → place a z ∈ f.black
  separate : ∀ a ∈ kept, ∀ b ∈ kept, a ≠ b → ∀ x y,
    Strip.onRows (label a) x → Strip.onRows (label b) y → place a x ≠ place b y

namespace Strips
open Strip
variable {tag : α → ℕ} {S : Finset α} (H : Strips f tag S)

def record (a : α) (e : Strip.Arc (tag a)) : Site × Site :=
  (H.place a (fromPt e), H.place a (toPt e)-H.place a (fromPt e))

def edges (a : α) := univ.image (H.record a)

theorem count (a : α) (ha : a ∈ S) : (H.edges a).card = (8*tag a+9)*2 := by
  have inj : Function.Injective (H.record a) := by
    intro e t eq
    simp only [record,Prod.mk.injEq] at eq
    have h := eq.2
    rw [eq.1] at h
    exact identify (H.unique a ha eq.1) (H.unique a ha (sub_left_inj.mp h))
  rw [edges,card_image_of_injective _ inj,card_univ,Fintype.card_prod,links,Fintype.card_bool]

theorem included : S.biUnion H.edges ⊆ inside f.black := by
  intro z hz
  obtain ⟨a,ha,m⟩ := mem_biUnion.mp hz
  obtain ⟨e,_,rfl⟩ := mem_image.mp m
  obtain ⟨x,y,u⟩ := endpoints e
  refine mem_filter.mpr ⟨mem_product.mpr ⟨H.filled a ha _ x,H.step a ha _ _ u⟩,?_⟩
  simp only [record,add_sub_cancel]
  exact H.filled a ha _ y

theorem distinct : (S : Set α).PairwiseDisjoint H.edges := by
  intro a ha b hb ne
  refine disjoint_left.mpr ?_
  intro z p q
  obtain ⟨e,_,rfl⟩ := mem_image.mp p
  obtain ⟨t,_,eq⟩ := mem_image.mp q
  exact H.separate a ha b hb ne _ _ (endpoints e).1 (endpoints t).1
    (congrArg Prod.fst eq.symm)

include H in
theorem lower (cap : Isolated w) : ∑ a ∈ S, (8*tag a+9) ≤ f.score := by
  have h := card_le_card H.included
  rw [card_biUnion H.distinct,← f.ordered_geometric,f.ordered_twice,f.forward_count,
    cap.no_bonds,card_empty,add_zero] at h
  have eq : ∑ a ∈ S, (H.edges a).card = (∑ a ∈ S, (8*tag a+9))*2 := by
    rw [sum_mul]
    exact sum_congr rfl H.count
  rw [eq] at h
  omega

end Strips
end TriAPX
