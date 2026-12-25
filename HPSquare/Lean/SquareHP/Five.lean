module

public import SquareHP.Through

/-! Five-row programs and the count of middle sites with a two-step
    extension to each outer row. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
open scoped Classical
variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)
  {l : ℕ} {x : HPos B.schedule.tape.word}

def Block (l : ℕ) := l = 4 ∨ l = 10 ∨ l = 16

theorem Block.range (h : Block l) : l+4 ≤ 20 := by unfold Block at h; omega

theorem Block.width (h : Block l) (s : Size) (r : ℕ) (a : l ≤ r) (b : r ≤ l+4) :
    s.width r = s.width l := by
  unfold Block at h
  unfold Size.width
  split_ifs <;> omega

theorem local_loss (h : Block l) :
    B.loss f (l+1) + B.loss f (l+3) ≤ s.ceiling - f.score := by
  unfold Block at h
  exact B.loss_bound f (by omega) (by omega) (by omega)

noncomputable def centers (l : ℕ) :=
  (B.pool (l+2)).filter fun i =>
    B.Through f i (l+1) l ∧ B.Through f i (l+3) (l+4)

theorem mem_centers :
    x ∈ B.centers f l ↔ B.lineNo x = l+2 ∧
      B.Through f x (l+1) l ∧ B.Through f x (l+3) (l+4) := by
  rw [centers, Finset.mem_filter,B.mem_pool]

theorem centers_size (low : 672*(s.ceiling-f.score) < s.mobile) (h : Block l) :
    s.width l ≤ (B.centers f l).card + 4*(B.loss f (l+1) + B.loss f (l+3)) := by
  let U := B.pool (l+2)
  let V := B.shared f (l+2) (l+1) (l+3)
  let L := B.blocked f (l+2) (l+1) (l+3) l
  let R := B.blocked f (l+2) (l+3) (l+1) (l+4)
  have left : Flank (l+1) (l+2) l := Or.inl ⟨rfl,rfl⟩
  have right : Flank (l+3) (l+2) (l+4) := Or.inr ⟨rfl,rfl⟩
  have a := h.range
  have p := h.width s (l+1) (by omega) (by omega)
  have q := h.width s (l+3) (by omega) (by omega)
  have u := h.width s (l+2) (by omega) (by omega)
  have v := h.width s (l+4) (by omega) (by omega)
  have dl := B.missed f low left (by omega) (by omega) (u.trans p.symm) p.symm
  have dr := B.missed f low right (by omega) a (u.trans q.symm) (v.trans q.symm)
  have bl : L.card ≤ 2*B.loss f (l+3) :=
    (B.blocked_size f low left (by omega : l+1 ≠ l+3)).trans dr
  have br : R.card ≤ 2*B.loss f (l+1) :=
    (B.blocked_size f low right (by omega : l+3 ≠ l+1)).trans dl
  have miss : (U \ V).card ≤ 2*B.loss f (l+1) + 2*B.loss f (l+3) :=
    (B.unshared f _ _ _).trans (Nat.add_le_add dl dr)
  have sub : V ⊆ B.centers f l ∪ (L ∪ R) := by
    intro i hi
    obtain ⟨r,t,y⟩ := (B.mem_shared f).mp hi
    by_cases tx : B.Through f i (l+1) l
    · by_cases ty : B.Through f i (l+3) (l+4)
      · exact Finset.mem_union_left _ ((B.mem_centers f).mpr ⟨r,tx,ty⟩)
      · have rev := (B.mem_shared f).mpr ⟨r,y,t⟩
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨rev,ty⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,tx⟩))
  have tot : (U \ V).card + V.card = U.card :=
    Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
  have eq : U.card = s.width l := (B.pool_size (by omega : l+2 ≤ 20)).trans u
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have := Finset.card_union_le L R
  omega

theorem includes_global {i : B.Entry f} (hi : i ∈ B.good f) (h : Block l) :
    B.post f i (l+2) ∈ B.centers f l := by
  have u := h.range
  have r := (B.aligned f).row i hi
  have a := (B.aligned f).edge i hi
  exact (B.mem_centers f).mpr ⟨r _ (by omega) (by omega),
    ⟨B.post f i (l+1),B.post f i l,r _ (by omega) (by omega),r _ (by omega) (by omega),
     (a (l+1) (by omega) (by omega)).symm,(a l (by omega) (by omega)).symm⟩,
    ⟨B.post f i (l+3),B.post f i (l+4),r _ (by omega) (by omega),r _ (by omega) u,
     a (l+2) (by omega) (by omega),a (l+3) (by omega) (by omega)⟩⟩

end SquareHP.Rails.Size.Program
