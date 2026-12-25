module

public import SquareFold.EntryPartners

/-! With a center marker and a later partner marker there
must be an intervening token. Both center and tip sets have
spacing four, so the marker separation is at least five. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareHP SquareFold.Units

theorem intervening {L Z : List Token} {x y : ℤ}
    (p : L.Pairwise (fun a b => site a < site b)) (h : L.IsChain (room Z))
    (i : Sum.inl x ∈ L) (j : Sum.inr y ∈ L)
    (a : Sum.inl x ∈ Z) (b : Sum.inr y ∈ Z) (e : x < y) :
    ∃ t ∈ L, x < site t ∧ site t < y := by
  obtain ⟨A,S,rfl⟩ := List.mem_iff_append.mp i
  obtain ⟨_,s,q⟩ := List.pairwise_append.mp p
  have g : Sum.inr y ∈ Sum.inl x::S := (List.mem_append.mp j).resolve_left fun k =>
    e.asymm (q _ k _ List.mem_cons_self)
  have u := (List.mem_cons.mp g).resolve_left (by simp)
  cases S with
  | nil => contradiction
  | cons t S =>
    rcases List.mem_cons.mp u with rfl|m
    · exact (List.isChain_iff_forall_rel_of_append_cons_cons.mp h
        (l₁ := A) (l₂ := S) rfl x y rfl rfl a b).elim
    obtain ⟨l,r⟩ := List.pairwise_cons.mp s
    exact ⟨t,by simp,l t List.mem_cons_self,(List.pairwise_cons.mp r).1 _ m⟩

variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {x y : ℤ}

theorem tip_spacing (s : Sides A B) (i : x ∈ tips (X rev B))
    (j : y ∈ tips (X rev B)) (a : x < y) : x+4 ≤ y := by
  have := s.partners (Finset.mem_sdiff.mp i).1 (Finset.mem_sdiff.mp j).1
  have := tips_skip i j
  omega

theorem marker_distance {Z : List Token} (s : Sides A B) (d : Disjoint A B)
    (h : (inventory A B rev).IsChain (room Z))
    (i : x ∈ X rev (centers A)) (j : y ∈ tips (X rev B))
    (a : Sum.inl x ∈ Z) (b : Sum.inr y ∈ Z) (e : x < y) : x+5 ≤ y := by
  have r := disjoint d rev
  have p : ((inventory A B rev).map site).Pairwise (· < ·) := by
    rw [inventory,last_order]
    exact (Finset.sortedLT_sort _).pairwise
  have u : Sum.inl x ∈ inventory A B rev :=
    List.mem_map.mpr ⟨x,(Finset.mem_sort _).mpr (Finset.mem_union_left _ i),by simp [tagged,i]⟩
  have v : Sum.inr y ∈ inventory A B rev :=
    List.mem_map.mpr ⟨y,(Finset.mem_sort _).mpr (Finset.mem_union_right _ j),
      by simp [tagged,Finset.disjoint_right.mp r j]⟩
  obtain ⟨t,m,l,c⟩ := intervening (List.pairwise_map.mp p) h u v a b e
  have f := List.mem_map_of_mem (f := site) m
  rw [inventory,last_order,Finset.mem_sort,Finset.mem_union] at f
  rcases f with f|f
  · have := s.spaced rev _ i _ f l
    omega
  have := tip_spacing s f j c
  omega

end SquareFold.Alignment
