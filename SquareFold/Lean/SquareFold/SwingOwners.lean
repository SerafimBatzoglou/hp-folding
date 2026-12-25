module

public import SquareFold.SwingSites

/-! The owner of an isolated center is the next Y head. Move each
label back one place, to the midpoint when the unit is a double.
No isolated center is crossed or reached by this change. -/
@[expose] public section
namespace SquareFold.Swing
open SquareHP SquareFold.Units Units.Arc
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {x y u v : ℤ}

def liveLabels (rev : Bool) (A B : Finset (Idx w)) :=
  (armB rev B).filter (fun z => 0 < outX rev A B z)

theorem two_labels (two : (lengthsX rev A B).length = 2) :
    ∃ u v : ℤ, u < v ∧ liveLabels rev A B = {u+1,v+1} := by
  rw [lengthsX,bin_card] at two
  obtain ⟨a,b,n,e⟩ := Finset.card_eq_two.mp two
  rcases lt_or_gt_of_ne n with h|h
  · exact ⟨a-1,b-1,by omega,by rw [sub_add_cancel,sub_add_cancel]; exact e⟩
  exact ⟨b-1,a-1,by omega,by rw [sub_add_cancel,sub_add_cancel,Finset.pair_comm]; exact e⟩

theorem label_site (i : y ∈ armB rev B) : y ∈ X rev B := by
  have j := reflected.mp (head_mem (reflected.mp i))
  rwa [sub_sub_cancel] at j

theorem next_label (d : Disjoint A B) (p : x ∈ free rev A B) (ne : (armB rev B).Nonempty) :
    ∃ a : ℤ, a+1 ∈ liveLabels rev A B ∧
      ∀ z : ℤ, z+1 ∈ armB rev B → z ≠ x ∧ (a = z ∨ Arc.between x a z) := by
  let H := heads (Y rev B)
  have pos : H.Nonempty := by
    obtain ⟨k,j⟩ := ne
    exact ⟨_,reflected.mp j⟩
  let t := predecessor H (-1-x)
  have m : t ∈ H := predecessor_mem pos _
  let a := -2-t
  have ha : a+1 ∈ armB rev B := by rw [armB,reflected,show -1-(a+1)=t by unfold a; omega]; exact m
  have iso := (free_sub p).2
  have off : -1-x ∉ H := by
    intro e
    have b : x ∈ X rev B := by simpa using reflected.mp (head_mem e)
    exact (sep_coord d iso b).1 rfl
  refine ⟨a,Finset.mem_filter.mpr ⟨ha,?_⟩,?_⟩
  · obtain ⟨i,k,j⟩ := Finset.mem_image.mp iso
    apply Finset.card_pos.mpr
    refine ⟨i,Finset.mem_filter.mpr ⟨k,?_⟩⟩
    rw [ownerX,j]
    change -1-t = a+1
    unfold a
    omega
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

theorem split_order (d : Disjoint A B) (uv : u < v)
    (labels : liveLabels rev A B = {u+1,v+1})
    (p : x ∈ free rev A B) (q : y ∈ mids rev B)
    (same : roll (Sites.period w) u x < v ↔ roll (Sites.period w) u y < v) :
    roll (Sites.period w) u y < roll (Sites.period w) u x := by
  have l : u+1 ∈ armB rev B := (Finset.mem_filter.mp
    (show u+1 ∈ liveLabels rev A B by rw [labels]; simp)).1
  have r : v+1 ∈ armB rev B := (Finset.mem_filter.mp
    (show v+1 ∈ liveLabels rev A B by rw [labels]; simp)).1
  obtain ⟨a,h,e⟩ := next_label d p ⟨_,l⟩
  rw [labels,Finset.mem_insert,Finset.mem_singleton] at h
  have g := e u l
  have j := e v r
  have k := e y (mid_endpoints q).2.2
  have a₁ := same_room (free_sub p).1 (label_site r)
  have a₂ := same_room (mid_endpoints q).2.1 (label_site r)
  have a₃ := same_room (free_sub p).1 (mid_endpoints q).2.1
  unfold Arc.between at *
  unfold roll at *
  split_ifs at * <;> omega

end SquareFold.Swing
