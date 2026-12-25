module

public import SquareFold.CutIndex

/-! Each fiber of the cut label is a nested matching, using every
eligible representative on both sides. -/
@[expose] public section
namespace SquareFold.Cuts

variable {A B R : Finset ℤ} {c k x y u v : ℤ}

theorem pos_bound (hc : c ∈ cuts A B) (hx : x ∈ A ∪ B) :
    0 ≤ pos A B c x ∧ pos A B c x < size A B := by
  have := Finset.mem_Ico.mp hc
  have := rank_bounds hx
  unfold pos
  omega

theorem cut_inj (hc : c ∈ cuts A B) (hk : k ∈ cuts A B)
    (e : pos A B c x = pos A B k x) : c = k := by
  have := Finset.mem_Ico.mp hc
  have := Finset.mem_Ico.mp hk
  unfold pos at e
  omega

theorem pos_inj (hx : x ∈ A ∪ B) (hy : y ∈ A ∪ B)
    (e : pos A B c x = pos A B c y) : x = y := by
  have := rank_bounds hx
  have := rank_bounds hy
  unfold pos at e
  by_contra ne
  rcases lt_or_gt_of_ne ne with t|t
  · have := rank_lt hx t
    omega
  have := rank_lt hy t
  omega

theorem lift_strict (sub : R ⊆ A ∪ B) (hx : x ∈ R) (hy : y ∈ R)
    (h : pos A B c x < pos A B c y) : lift A B c R x < lift A B c R y := by
  have := rank_bounds (sub hx)
  have := rank_bounds (sub hy)
  have := below hx
  have := bounds R y
  unfold lift
  unfold pos at h
  rcases lt_trichotomy x y with t|rfl|t
  · have := strict hx t
    have := rank_lt (sub hx) t
    omega
  · omega
  have := rank_lt (sub hy) t
  omega

theorem lift_inj (sub : R ⊆ A ∪ B) (hx : x ∈ R) (hy : y ∈ R)
    (h : lift A B c R x = lift A B c R y) : x = y := by
  rcases lt_trichotomy (pos A B c x) (pos A B c y) with t|e|t
  · exact ((lift_strict sub hx hy t).ne h).elim
  · exact pos_inj (sub hx) (sub hy) e
  exact ((lift_strict sub hy hx t).ne h.symm).elim

theorem lift_order (sub : R ⊆ A ∪ B) (hx : x ∈ R) (hy : y ∈ R) :
    lift A B c R x < lift A B c R y ↔ pos A B c x < pos A B c y := by
  refine ⟨fun h => ?_,lift_strict sub hx hy⟩
  by_contra! bad
  rcases bad.eq_or_lt with eq|lt
  · exact h.ne (by rw [pos_inj (sub hy) (sub hx) eq])
  exact (lift_strict sub hy hx lt).not_ge h.le

theorem nested (hx : x ∈ A) (hu : u ∈ A) (hy : y ∈ B) (hv : v ∈ B)
    (h : Fits A B c x y) (g : Fits A B c u v) :
    pos A B c x < pos A B c u ↔ pos A B c v < pos A B c y := by
  rw [← lift_order Finset.subset_union_left hx hu,← lift_order Finset.subset_union_right hv hy]
  have := h.equal
  have := g.equal
  omega

theorem uniqueY (hy : y ∈ B) (hv : v ∈ B) (h : Fits A B c x y) (g : Fits A B c x v) :
    y = v := by
  apply lift_inj (A := A) (c := c) Finset.subset_union_right hy hv
  have := h.equal
  have := g.equal
  omega

theorem uniqueX (hx : x ∈ A) (hu : u ∈ A) (h : Fits A B c x y) (g : Fits A B c u y) :
    x = u := by
  apply lift_inj (B := B) (c := c) Finset.subset_union_left hx hu
  have := h.equal
  have := g.equal
  omega

/-- The partners of a fixed X run once through all |B| possible
positions of X on the first arc. -/
theorem allX (d : Disjoint A B) (hx : x ∈ A) :
    (B.image fun y => pos A B (label A B (x,y)) x) = Finset.Ico 0 (B.card : ℤ) := by
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_Ico.mpr (fits d hx hy).left
  rw [Int.card_Ico,Finset.card_image_of_injOn]
  · omega
  intro y hy v hv e
  have h := fits d hx hy
  have g := fits d hx hv
  rw [cut_inj h.valid g.valid e] at h
  exact uniqueY hy hv h g

theorem allY (d : Disjoint A B) (hy : y ∈ B) :
    (A.image fun x => pos A B (label A B (x,y)) y) =
      Finset.Ico (B.card : ℤ) (size A B) := by
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_Ico.mpr (fits d hx hy).right
  rw [Int.card_Ico,Finset.card_image_of_injOn]
  · unfold size
    omega
  intro x hx u hu e
  have h := fits d hx hy
  have g := fits d hu hy
  rw [cut_inj h.valid g.valid e] at h
  exact uniqueX hx hu h g

theorem coversX (d : Disjoint A B) (hc : c ∈ cuts A B) (hx : x ∈ A)
    (e : pos A B c x < B.card) : ∃ y ∈ B, label A B (x,y) = c := by
  have hp := (pos_bound hc (Finset.mem_union_left _ hx)).1
  have z : pos A B c x ∈ Finset.Ico 0 (B.card : ℤ) := Finset.mem_Ico.mpr ⟨hp,e⟩
  rw [← allX d hx] at z
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp z
  exact ⟨y,hy,cut_inj (fits d hx hy).valid hc he⟩

theorem coversY (d : Disjoint A B) (hc : c ∈ cuts A B) (hy : y ∈ B)
    (e : (B.card : ℤ) ≤ pos A B c y) : ∃ x ∈ A, label A B (x,y) = c := by
  have hp := (pos_bound hc (Finset.mem_union_right _ hy)).2
  have z := Finset.mem_Ico.mpr (And.intro e hp)
  rw [← allY d hy] at z
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp z
  exact ⟨x,hx,cut_inj (fits d hx hy).valid hc he⟩

end SquareFold.Cuts
