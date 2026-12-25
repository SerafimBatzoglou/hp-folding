module

public import SquareFold.ReturnWitness

/-! Restrict to the free centers in two prescribed X bins. The
other X bins disappear, while all Y midpoints remain available. -/
@[expose] public section
namespace SquareFold.Swing
open SquareHP SquareFold.Units Units.Arc
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {x y u v : ℤ}

def joined (rev : Bool) (A B : Finset (Idx w)) (u v : ℤ) :=
  partX rev A B u ∪ partX rev A B v

def picked (rev : Bool) (A B : Finset (Idx w)) (u v : ℤ) :=
  X rev (centers A ∩ joined rev A B u v)

theorem joined_sub : joined rev A B u v ⊆ isolated A B :=
  Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem picked_sub : picked rev A B u v ⊆ free rev A B :=
  Finset.image_mono _ (Finset.inter_subset_inter (Finset.Subset.refl _) joined_sub)

theorem picked_size (rev : Bool) (A B : Finset (Idx w)) (n : u ≠ v) :
    (outX rev A B u:ℤ)+outX rev A B v ≤ (picked rev A B u v).card+lost A B := by
  have d : Disjoint (partX rev A B u) (partX rev A B v) := by
    rw [Finset.disjoint_left]
    intro x i j
    exact n ((Finset.mem_filter.mp i).2.symm.trans (Finset.mem_filter.mp j).2)
  have sub : joined rev A B u v \ centers A ⊆ isolated A B \ centers A :=
    Finset.sdiff_subset_sdiff joined_sub (Finset.Subset.refl _)
  have h := Finset.card_le_card sub
  have k := Finset.card_sdiff_add_card_inter (joined rev A B u v) (centers A)
  rw [Finset.inter_comm,show (joined rev A B u v).card = _ from Finset.card_union_of_disjoint d] at k
  rw [picked,X_card]
  change ((partX rev A B u).card:ℤ)+(partX rev A B v).card ≤ _+↑(isolated A B \ centers A).card
  omega

theorem picked_label (d : Disjoint A B) (p : x ∈ picked rev A B (u+1) (v+1)) (ne : (armB rev B).Nonempty) :
    ∃ a : ℤ, a ∈ ({u,v} : Finset ℤ) ∧
      ∀ z : ℤ, z+1 ∈ armB rev B → z ≠ x ∧ (a = z ∨ Arc.between x a z) := by
  let H := heads (Y rev B)
  have pos : H.Nonempty := by
    obtain ⟨k,j⟩ := ne
    exact ⟨_,reflected.mp j⟩
  let t := predecessor H (-1-x)
  have m : t ∈ H := predecessor_mem pos _
  let a := -2-t
  have ha : a+1 ∈ armB rev B := by rw [armB,reflected,show -1-(a+1)=t by unfold a; omega]; exact m
  have iso := (free_sub (picked_sub p)).2
  have off : -1-x ∉ H := by
    intro e
    have b : x ∈ X rev B := by simpa using reflected.mp (head_mem e)
    exact (sep_coord d iso b).1 rfl
  refine ⟨a,?_,?_⟩
  · obtain ⟨i,k,j⟩ := Finset.mem_image.mp p
    have mem := (Finset.mem_inter.mp k).2
    have val : ownerX rev B i = a+1 := by
      rw [ownerX,j]
      change -1-t = a+1
      unfold a
      omega
    rw [Finset.mem_insert,Finset.mem_singleton]
    rcases Finset.mem_union.mp mem with b|b <;> have := (Finset.mem_filter.mp b).2 <;> omega
  intro z g
  have b := sep_coord d iso (label_site g)
  have c := sep_coord d iso (label_site ha)
  refine ⟨by omega,?_⟩
  by_cases eq : a = z
  · exact Or.inl eq
  right
  have k := next_order m (reflected.mp g) (y := -1-x) rfl off (by unfold a at eq; omega)
  unfold Arc.between at *
  unfold a at *
  omega

theorem picked_order (d : Disjoint A B) (uv : u < v)
    (l : u+1 ∈ armB rev B) (r : v+1 ∈ armB rev B)
    (p : x ∈ picked rev A B (u+1) (v+1)) (q : y ∈ mids rev B)
    (same : roll (Sites.period w) u x < v ↔ roll (Sites.period w) u y < v) :
    roll (Sites.period w) u y < roll (Sites.period w) u x := by
  obtain ⟨a,h,e⟩ := picked_label d p ⟨_,l⟩
  rw [Finset.mem_insert,Finset.mem_singleton] at h
  have g := e u l
  have j := e v r
  have k := e y (mid_endpoints q).2.2
  have a₁ := same_room (free_sub (picked_sub p)).1 (label_site r)
  have a₂ := same_room (mid_endpoints q).2.1 (label_site r)
  have a₃ := same_room (free_sub (picked_sub p)).1 (mid_endpoints q).2.1
  unfold Arc.between at *
  unfold roll at *
  split_ifs at * <;> omega

end SquareFold.Swing
