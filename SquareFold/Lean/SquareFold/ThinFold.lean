module

public import SquareFold.Thin

/-! Separate the actual free populations of two prescribed bins. -/
@[expose] public section
namespace SquareFold.Swing
open SquareHP SquareFold.Units
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {x u v : ℤ}

def oneBin (rev : Bool) (A B : Finset (Idx w)) (u : ℤ) :=
  X rev (centers A ∩ partX rev A B u)

theorem one_sub : oneBin rev A B u ⊆ free rev A B :=
  Finset.image_mono _ (Finset.inter_subset_inter (Finset.Subset.refl _) (Finset.filter_subset _ _))

theorem one_side (d : Disjoint A B) (ne : u ≠ v)
    (l : u+1 ∈ armB rev B) (r : v+1 ∈ armB rev B)
    (p : x ∈ oneBin rev A B (u+1)) : Arc.between x u v := by
  have m : x ∈ picked rev A B (u+1) (u+1) := by simpa [picked,joined,oneBin] using p
  obtain ⟨a,e,k⟩ := picked_label d m ⟨_,l⟩
  have h : a = u := by simpa using e
  subst a
  exact (k v r).2.resolve_left ne

theorem thin_positions (s : Alignment.Sides A B) (d : Disjoint A B) (uv : u < v)
    (l : u+1 ∈ armB rev B) (r : v+1 ∈ armB rev B) :
    let S := (picked rev A B (u+1) (v+1)).image (roll (Sites.period w) u)
    Thin (front S v).card (back S v).card →
      Thin (oneBin rev A B (u+1)).card (oneBin rev A B (v+1)).card := by
  intro S h
  have t := tight_sites s d rev
  have e (z : ℤ) := t.roll_card (Sites.board rev A).pos
    ((one_sub (A := A) (B := B) (rev := rev) (u := z)).trans Finset.subset_union_left) u
  rw [← e (u+1),← e (v+1)]
  apply h.rev.mono
  · apply Finset.card_le_card
    intro y m
    obtain ⟨x,p,rfl⟩ := Finset.mem_image.mp m
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ?_,?_⟩
    · exact Finset.image_mono _
        (Finset.inter_subset_inter (Finset.Subset.refl _) Finset.subset_union_left) p
    have := one_side d uv.ne l r p
    have := same_room (free_sub (one_sub p)).1 (label_site r)
    unfold Arc.between at *
    unfold roll
    split <;> omega
  apply Finset.card_le_card
  intro y m
  obtain ⟨x,p,rfl⟩ := Finset.mem_image.mp m
  refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ?_,?_⟩
  · exact Finset.image_mono _
      (Finset.inter_subset_inter (Finset.Subset.refl _) Finset.subset_union_right) p
  have := one_side d uv.ne' r l p
  unfold Arc.between at *
  unfold roll
  split <;> omega

theorem thin_fold (w : Word) (c : ℕ) (rev : Bool) (u v : ℤ) :
    let A := (arms w c).1
    let B := (arms w c).2
    u < v → u+1 ∈ armB rev B → v+1 ∈ armB rev B →
    ∃ f : Fold w, score c f < 26 → 17 ≤ (mids rev B).card →
      Thin (oneBin rev A B (u+1)).card (oneBin rev A B (v+1)).card := by
  intro A B uv left right
  have d : Disjoint A B := arms_disjoint w c
  have s : Alignment.Sides A B := Alignment.arm_sides w c
  have un : A ∪ B = selected w c := by
    unfold A B arms selected
    dsimp only
    split
    · rfl
    exact Finset.union_comm _ _
  obtain ⟨a,g⟩ := groups (Finset.subset_union_left.trans (le_of_eq un))
    (Finset.subset_union_right.trans (le_of_eq un)) rev
  obtain ⟨f,h⟩ := thin_blocks (b := Sites.board rev (selected w c))
    (tight_sites s d rev) a
    (g.restrict (picked_sub (u := u+1) (v := v+1))) u v (by
      intro x hx y hy
      obtain ⟨mx,p⟩ := Finset.mem_filter.mp hx
      obtain ⟨my,q⟩ := Finset.mem_filter.mp hy
      obtain ⟨x',i,rfl⟩ := Finset.mem_image.mp mx
      obtain ⟨y',j,rfl⟩ := Finset.mem_image.mp my
      exact picked_order d uv left right j i (iff_of_true q p)) (by
      intro x hx y hy
      obtain ⟨mx,p⟩ := Finset.mem_filter.mp hx
      obtain ⟨my,q⟩ := Finset.mem_filter.mp hy
      obtain ⟨x',i,rfl⟩ := Finset.mem_image.mp mx
      obtain ⟨y',j,rfl⟩ := Finset.mem_image.mp my
      exact picked_order d uv left right j i (iff_of_false q p))
  refine ⟨Drawing.restoreWalk rev f,fun low many => thin_positions s d uv left right (h ?_ many)⟩
  unfold score at low
  rw [Drawing.restore_paid] at low
  change paid f (Drawing.readSites rev (selected w c)) < 26
  omega

end SquareFold.Swing
