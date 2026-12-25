module
public import TriAPX.Ports

/-! A sharp score bound for isolated hydrophobics with polar ends.
The block starts are exactly H positions with no H two steps before. -/
@[expose] public section
namespace TriAPX
open Finset

structure Isolated (w : Word) : Prop where
  capped : ∀ i ∈ hs w, 0 < i.val ∧ i.val + 1 < w.length
  sep : ∀ i ∈ hs w, ∀ j ∈ hs w, i.val + 1 ≠ j.val

variable {w : Word}

def prev (i : Idx w) : Idx w := ⟨i.val-1, by omega⟩

def nextIdx (i : Idx w) : Idx w :=
  ⟨min (i.val+1) (w.length-1), by omega⟩

def starts (w : Word) : Finset (Idx w) :=
  (hs w).filter fun i => ∀ j ∈ hs w, j.val+2 ≠ i.val

theorem Isolated.prev_eq (cap : Isolated w) {i : Idx w} (h : i ∈ hs w) :
    (prev i).val+1 = i.val := by
  have := cap.capped i h
  simp only [prev]
  omega

theorem Isolated.next_eq (cap : Isolated w) {i : Idx w} (h : i ∈ hs w) :
    i.val+1 = (nextIdx i).val := by
  have := cap.capped i h
  simp only [nextIdx]
  omega

theorem Isolated.no_bonds (cap : Isolated w) : bonds w = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨i,j⟩ h
  obtain ⟨hh,e⟩ := mem_filter.mp h
  obtain ⟨hi,hj⟩ := mem_product.mp hh
  exact cap.sep _ hi _ hj e

namespace Fold

variable (f : Fold w)

def ports (x : Site) : Finset Site :=
  (hs w).biUnion fun i =>
    if f.pos i = x then {f.pos (prev i), f.pos (nextIdx i)} else ∅

theorem ports_eq {i : Idx w} (hi : i ∈ hs w) :
    f.ports (f.pos i) = {f.pos (prev i),f.pos (nextIdx i)} := by
  ext x
  simp only [ports, mem_biUnion,f.avoid.eq_iff]
  constructor
  · rintro ⟨j,_,h⟩
    split at h
    · rename_i eq
      exact eq ▸ h
    exact (notMem_empty x h).elim
  intro h
  exact ⟨i,hi,by simpa only [ite_true] using h⟩

theorem external (cap : Isolated w) : External f.ports f.black where
  count x hx := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [f.ports_eq hi,card_insert_of_notMem,card_singleton]
    simp only [mem_singleton, f.avoid.eq_iff]
    intro e
    have := congrArg Fin.val e
    have := cap.prev_eq hi
    have := cap.next_eq hi
    omega
  outside x hx := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [f.ports_eq hi]
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl|rfl
    · rw [mem_sdiff,mem_around,pos_black]
      exact ⟨(f.step _ _ (cap.prev_eq hi)).symm, fun h => cap.sep _ h _ hi (cap.prev_eq hi)⟩
    rw [mem_sdiff,mem_around,pos_black]
    exact ⟨f.step _ _ (cap.next_eq hi),fun h => cap.sep _ hi _ h (cap.next_eq hi)⟩

theorem ordered_isolated (cap : Isolated w) :
    (inside f.black).card = 2 * f.score := by
  rw [← f.ordered_geometric, f.ordered_twice,f.forward_count,cap.no_bonds,card_empty,Nat.add_zero]

def rightPorts (S : Finset (Idx w)) := S.image fun i => f.pos (nextIdx i)
def leftPorts (S : Finset (Idx w)) := S.image fun i => f.pos (prev i)

theorem card_right (cap : Isolated w) {S : Finset (Idx w)} (s : S ⊆ hs w) :
    (f.rightPorts S).card = S.card := by
  apply card_image_of_injOn
  intro i hi j hj h
  have eq := congrArg Fin.val (f.avoid h)
  have := cap.next_eq (s hi)
  have := cap.next_eq (s hj)
  exact Fin.ext (by omega)

theorem card_left (cap : Isolated w) {S : Finset (Idx w)} (s : S ⊆ hs w) :
    (f.leftPorts S).card = S.card := by
  apply card_image_of_injOn
  intro i hi j hj h
  have eq := congrArg Fin.val (f.avoid h)
  have := cap.prev_eq (s hi)
  have := cap.prev_eq (s hj)
  exact Fin.ext (by omega)

theorem start_disjoint (cap : Isolated w) :
    Disjoint (f.rightPorts (hs w)) (f.leftPorts (starts w)) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,e⟩ := mem_image.mp hy
  obtain ⟨hh,h⟩ := mem_filter.mp hj
  have eq := congrArg Fin.val (f.avoid e)
  have := cap.next_eq hi
  have := cap.prev_eq hh
  exact h i hi (by omega)

theorem ports_cover :
    f.rightPorts (hs w) ∪ f.leftPorts (starts w) ⊆ f.black.biUnion f.ports := by
  intro x hx
  rcases mem_union.mp hx with h|h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨_,f.pos_black.mpr hi,by simp [f.ports_eq hi]⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have hh := (mem_filter.mp hi).1
  exact mem_biUnion.mpr ⟨_,f.pos_black.mpr hh,by simp [f.ports_eq hh]⟩

/-- Section 2, without dividing by two. No condition on the shape of the fold. -/
theorem score_blocks (cap : Isolated w) :
    2 * f.score + (starts w).card ≤ 4 * (hs w).card := by
  have h := card_le_card f.ports_cover
  rw [card_union_of_disjoint (f.start_disjoint cap), f.card_right cap (Subset.refl _),
    f.card_left cap (S := starts w) (filter_subset ..)] at h
  have b := (f.external cap).budget
  rw [f.ordered_isolated cap,f.card_black] at b
  omega

end Fold
end TriAPX
