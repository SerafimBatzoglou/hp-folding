module

public import SquareFold.PriorUnused

/-! For two physical tokens separated by a single step the
inventory chain compares those exact tokens. -/
@[expose] public section
namespace SquareFold.Alignment

theorem adjacent_int {α : Type} {f : α → ℤ} {L : List α} {a b : α}
    (p : L.Pairwise (fun x y => f x < f y)) (i : a ∈ L) (j : b ∈ L)
    (e : f b = f a + 1) : ∃ A B, L = A++a::b::B := by
  obtain ⟨A,S,rfl⟩ := List.mem_iff_append.mp i
  obtain ⟨_,s,q⟩ := List.pairwise_append.mp p
  have g : b ∈ a::S := (List.mem_append.mp j).resolve_left fun k => by
    have := q b k a List.mem_cons_self
    omega
  have u := (List.mem_cons.mp g).resolve_left (show b ≠ a by rintro rfl; omega)
  cases S with
  | nil => contradiction
  | cons c S =>
    rcases List.mem_cons.mp u with rfl|h
    · exact ⟨_,_,rfl⟩
    obtain ⟨l,r⟩ := List.pairwise_cons.mp s
    have m := l c List.mem_cons_self
    have n := (List.pairwise_cons.mp r).1 b h
    omega

variable {C T : Finset ℤ} {x y : ℤ} {Z : List Token}

theorem room_step (d : Disjoint C T) (p : (ordered C T).IsChain (room Z))
    (i : x ∈ C) (j : y ∈ T) (a : Sum.inl x ∈ Z) (b : Sum.inr y ∈ Z) : y ≠ x+1 := by
  have h : ((ordered C T).map site).Pairwise (· < ·) := by
    rw [last_order]
    exact (C ∪ T).sortedLT_sort.pairwise
  have u : Sum.inl x ∈ ordered C T :=
    List.mem_map.mpr ⟨x,(Finset.mem_sort _).mpr (Finset.mem_union_left _ i),
      by simp [tagged,i]⟩
  have v : Sum.inr y ∈ ordered C T :=
    List.mem_map.mpr ⟨y,(Finset.mem_sort _).mpr (Finset.mem_union_right _ j),
      by simp [tagged,Finset.disjoint_right.mp d j]⟩
  intro e
  obtain ⟨A,B,q⟩ := adjacent_int (f := site) (List.pairwise_map.mp h) u v e
  exact List.isChain_iff_forall_rel_of_append_cons_cons.mp p q x y rfl rfl a b

end SquareFold.Alignment
