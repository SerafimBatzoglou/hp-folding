module

public import SquareFold.ClosePeaks
public import SquareFold.ArcSites

/-! Specialize the close-turn peak bounds to bins of the input word. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP SquareFold.Units Near
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {u : ℤ}

theorem close_physical_slot {top : ℕ} (s : Alignment.Sides A B) (d : Disjoint A B)
    (l : A ⊆ D) (r : B ⊆ D) (z : Low (Sites.board rev D) top) (pos : 0 < top) (h : u ∈ armB rev B)
    (many : top+1 < (mids rev B).card) :
    ∃ x y t, CloseFirst x y (mids rev B).card t top ∧ x 0 = 0 ∧ x (mids rev B).card = units A ∧
      (outX rev A B u:ℤ) ≤ t + lost A B := by
  let b := Sites.board rev D
  let U := turn b (X rev (centers A)) (u-1)
  let V := turn b (mids rev B) (u-1)
  let S := turn b (free rev A B) (u-1)
  let R := finalGroup S V
  have p := physical s d l r rev
  have m := inside (label_site h)
  have q : Frame b U V (u-1) := p.rot (by omega) (by
    change _ < start w rev + Sites.period w
    omega)
  have sub : R ⊆ U := (show R ⊆ S from Finset.filter_subset _ _).trans
    (Finset.image_mono _ (Finset.image_mono _ Finset.inter_subset_left))
  have e : U.card = units A := by
    unfold U turn b
    rw [p.left.roll_card (Sites.board rev D).pos (Finset.Subset.refl _),X_card,center_card]
  have v : V.card = (mids rev B).card :=
    p.right.roll_card (Sites.board rev D).pos (Finset.Subset.refl _) _
  have clear : Clear b.n (free rev A B) (mids rev B) := fun _ i _ j => cross_gap s d i j
  have rc : Clear b.n R V := fun _ i => clear.roll_at (b := b) (u-1) _ (Finset.mem_filter.mp i).1
  obtain ⟨x,y,k,zero,last⟩ := q.close_slot z pos sub (fun _ j _ i => (Finset.mem_filter.mp i).2 _ j)
    rc (by omega)
  rw [v] at k last
  exact ⟨x,y,R.card,k,zero,last.trans e,bin_lower s d h⟩

theorem close_peak (s : Alignment.Sides A B) (d : Disjoint A B)
    (l : A ⊆ D) (r : B ⊆ D) (z : Low (Sites.board rev D) 12)
    (i : u ∈ armB rev B) (many : 13 < (mids rev B).card) :
    ((mids rev B).card = 17 → 32 ≤ units A → (outX rev A B u:ℤ) ≤ 6 + lost A B) ∧
    ((mids rev B).card = 17 → 29 ≤ units A → (outX rev A B u:ℤ) ≤ 7 + lost A B) ∧
    ((mids rev B).card = 16 → 30 ≤ units A → (outX rev A B u:ℤ) ≤ 8 + lost A B) ∧
    ((mids rev B).card = 15 → 31 ≤ units A → (outX rev A B u:ℤ) ≤ 9 + lost A B) := by
  obtain ⟨x,y,t,k,zero,last,low⟩ := close_physical_slot s d l r z (by decide) i many
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    intro eq big
    rw [eq] at k last
  · have := k.h13_17_32 (by omega)
    omega
  · have := k.h13_17_29 (by omega)
    omega
  · have := k.h13_16_30 (by omega)
    omega
  have := k.h13_15_31 (by omega)
  omega

end SquareFold.Swing.Arcs
