module

public import SquareFold.ArcSix

/-! Compare two actual X bins using the difference in midpoint
prefix counts between their cut coordinates. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP SquareFold.Units
variable {H : ℕ} {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {u v : ℤ}

theorem pair_positions {a b : ℕ} (s : Alignment.Sides A B) (d : Disjoint A B) (uv : u < v)
    (l : u+1 ∈ armB rev B) (r : v+1 ∈ armB rev B) :
    let S := (picked rev A B (u+1) (v+1)).image (roll (Sites.period w) u)
    TestPair H (front S v).card (back S v).card a b →
      TestPair H (oneBin rev A B (u+1)).card (oneBin rev A B (v+1)).card a b := by
  intro S h
  have t := tight_sites s d rev
  have e (z : ℤ) := t.roll_card (Sites.board rev A).pos
    ((one_sub (A := A) (B := B) (rev := rev) (u := z)).trans Finset.subset_union_left) u
  rw [← e (u+1),← e (v+1)]
  apply h.flip.lower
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

theorem pair_at (s : Alignment.Sides A B) (d : Disjoint A B)
    (l : A ⊆ D) (r : B ⊆ D) (z : Limited (Sites.board rev D) H)
    (uv : u < v) (left : u+1 ∈ armB rev B) (right : v+1 ∈ armB rev B) :
    let gap := count (mids rev B) v - count (mids rev B) u
    TestPair H (oneBin rev A B (u+1)).card (oneBin rev A B (v+1)).card
      gap ((mids rev B).card-gap) := by
  obtain ⟨a,g⟩ := groups l r rev
  apply pair_positions s d uv left right
  apply z.split_test (tight_sites s d rev) a
    (g.restrict (picked_sub (u := u+1) (v := v+1))) uv
  · intro x i
    have := same_room (mid_endpoints i).1 (label_site right)
    change v < x + Sites.period w
    omega
  · intro x hx y hy
    obtain ⟨mx,p⟩ := Finset.mem_filter.mp hx
    obtain ⟨my,q⟩ := Finset.mem_filter.mp hy
    obtain ⟨x',i,rfl⟩ := Finset.mem_image.mp mx
    obtain ⟨y',j,rfl⟩ := Finset.mem_image.mp my
    exact picked_order d uv left right j i (iff_of_true q p)
  intro x hx y hy
  obtain ⟨mx,p⟩ := Finset.mem_filter.mp hx
  obtain ⟨my,q⟩ := Finset.mem_filter.mp hy
  obtain ⟨x',i,rfl⟩ := Finset.mem_image.mp mx
  obtain ⟨y',j,rfl⟩ := Finset.mem_image.mp my
  exact picked_order d uv left right j i (iff_of_false q p)

theorem distance_pair (s : Alignment.Sides A B) (d : Disjoint A B)
    (l : A ⊆ D) (r : B ⊆ D) (z : Limited (Sites.board rev D) H)
    (uv : u < v) (left : u ∈ armB rev B) (right : v ∈ armB rev B) :
    let gap := count (mids rev B) (v-1) - count (mids rev B) (u-1)
    TestPair H (oneBin rev A B u).card (oneBin rev A B v).card
      gap ((mids rev B).card-gap) := by
  simpa only [sub_add_cancel] using
    pair_at s d l r z (show u-1 < v-1 by omega)
      (by rw [sub_add_cancel]; exact left) (by rw [sub_add_cancel]; exact right)

end SquareFold.Swing.Arcs
