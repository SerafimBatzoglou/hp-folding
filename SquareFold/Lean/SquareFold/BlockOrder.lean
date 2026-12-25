module

public import SquareFold.ClipSingles

/-! Order the integer line circularly from a physical coordinate.
Rank a cut among unit heads without introducing a wraparound bond. -/
@[expose] public section
namespace SquareFold.Units.Arc

def lt (u x y : ℤ) : Prop :=
  (x < y ∧ (y < u ∨ u ≤ x)) ∨ (y < x ∧ y < u ∧ u ≤ x)

instance (u x y : ℤ) : Decidable (lt u x y) := by unfold lt; infer_instance

variable {R : Finset ℤ} {u v x y z : ℤ}

theorem trans (a : lt u x y) (b : lt u y z) : lt u x z := by
  unfold lt at *
  omega

theorem flip (a : x ≠ y) : ¬ lt u x y ↔ lt u y x := by
  unfold lt
  omega

def slot (R : Finset ℤ) (u x : ℤ) := (R.filter (fun t => lt u t x)).card

theorem strict (m : x ∈ R) (a : lt u x y) : slot R u x < slot R u y := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset
    (Finset.monotone_filter_right _ (fun _ _ t => trans t a))).mpr ?_
  exact ⟨x,Finset.mem_filter.mpr ⟨m,a⟩,fun k => by
    have h : lt u x x := (Finset.mem_filter.mp k).2
    unfold lt at h
    omega⟩

theorem cut (R : Finset ℤ) (u : ℤ) {n : ℕ} (h : n < R.card) :
    ∃ v ∈ R, slot R u v = n := by
  have inj : Set.InjOn (slot R u) R := by
    intro x m y k e
    by_contra ne
    by_cases a : lt u x y
    · exact (strict m a).ne e
    exact (strict k ((flip ne).mp a)).ne e.symm
  have b : R.image (slot R u) ⊆ Finset.range R.card := by
    intro t m
    obtain ⟨x,p,rfl⟩ := Finset.mem_image.mp m
    apply Finset.mem_range.mpr
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ⟨x,p,?_⟩
    rw [Finset.mem_filter]
    simp [lt]
  have e := Finset.eq_of_subset_of_card_le b (by
    rw [Finset.card_image_of_injOn inj,Finset.card_range])
  exact Finset.mem_image.mp (e.symm ▸ Finset.mem_range.mpr h :
    n ∈ R.image (slot R u))

theorem extremes (ne : R.Nonempty) (v : ℤ) :
    ∃ p ∈ R, ∃ q ∈ R, ∀ y ∈ R, ¬ lt v y p ∧ ¬ lt v q y := by
  obtain ⟨p,m,a⟩ := Finset.exists_min_image R (slot R v) ne
  obtain ⟨q,k,b⟩ := Finset.exists_max_image R (slot R v) ne
  exact ⟨p,m,q,k,fun y h => ⟨fun t => (strict h t).not_ge (a y h),
    fun t => (strict k t).not_ge (b y h)⟩⟩

theorem after_owner (hu : u ∈ R) (hv : v ∈ R) (hx : x ∈ R)
    (o : predecessor R y = u) (a : y ≠ x) (b : y ≠ v) (c : y ≠ u) :
    lt v x y ↔ ¬ lt (u+1) x v := by
  have := Cuts.gap_order hu hx o a c
  have := Cuts.gap_order hu hv o b c
  unfold lt
  omega

theorem pair_order {s : Finset ℤ} (h : EvenSpace s) (p : x ∈ pairs s)
    (a : v ∈ heads s) (c : y ≠ x+1) (d : y ≠ x+2) :
    lt v (x+2) y ↔ lt v x y := by
  have := h _ (start p) _ (head_mem a)
  have e : v ≠ x+2 := by
    rintro rfl
    exact (Finset.mem_filter.mp a).2 (by rwa [show x+2-2=x by omega])
  unfold lt
  omega

end SquareFold.Units.Arc
