module

public import CubicHP.Reduction

/-! The small-minority reduction. A bounded set of marked residues suffices
to preserve every contact of any one prescribed fold. -/
@[expose] public section
namespace CubicHP.Ratio
variable {w : Word}

/-- Score on a specified set of positions, ignoring letters outside it. -/
def marked (f : Fold w) (s : Finset (Idx w)) : ℕ :=
  ∑ i ∈ s, (s.filter fun j => i.val+1 < j.val ∧ Adj (f.pos i) (f.pos j)).card

theorem marked_mono (f : Fold w) {s t : Finset (Idx w)} (sub : s ⊆ t) :
    marked f s ≤ marked f t := by
  unfold marked
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
  apply Finset.sum_le_sum
  intro i _
  apply Finset.card_le_card
  intro j h
  obtain ⟨hj,a⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨sub hj,a⟩

theorem marked_le (f : Fold w) {s : Finset (Idx w)} (sub : s ⊆ hs w) :
    marked f s ≤ f.score := marked_mono f sub

def support (f : Fold w) (p : ℕ) :=
  color w p ∪ (color w p).biUnion f.mates

theorem support_size (f : Fold w) (p : ℕ) (hp : p < 2) :
    (support f p).card ≤ (color w p).card + f.score := by
  apply (Finset.card_union_le _ _).trans
  rw [← f.counted_from p hp]
  exact Nat.add_le_add_left Finset.card_biUnion_le _

theorem support_sub (f : Fold w) (p : ℕ) : support f p ⊆ hs w := by
  intro i hi
  rcases Finset.mem_union.mp hi with a | b
  · exact (Finset.mem_filter.mp a).1
  · obtain ⟨_,_,m⟩ := Finset.mem_biUnion.mp b
    exact (f.mem_mates.mp m).1

theorem contact_in_support (f : Fold w) (p : ℕ) (hp : p < 2)
    {i j : Idx w} (hi : i ∈ hs w) (hj : j ∈ f.mates i) : i ∈ support f p := by
  by_cases e : i.val % 2 = p
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,e⟩)
  obtain ⟨h,along,a⟩ := f.mem_mates.mp hj
  have := f.adj_parity a
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨h,by omega⟩,
    f.mem_mates.mpr ⟨hi,fun b => along b.symm,adj_symm a⟩⟩

theorem support_score (f : Fold w) (p : ℕ) (hp : p < 2) :
    marked f (support f p) = f.score := by
  have sub := support_sub f p
  let right (i j : Idx w) := i.val+1 < j.val ∧ Adj (f.pos i) (f.pos j)
  have cover (i j : Idx w) (hi : i ∈ hs w) (hj : j ∈ hs w) (a : right i j) :
      i ∈ support f p ∧ j ∈ support f p := by
    obtain ⟨sep,adj⟩ := a
    exact ⟨contact_in_support f p hp hi (f.mem_mates.mpr
      ⟨hj,by unfold Along; omega,adj⟩),
      contact_in_support f p hp hj (f.mem_mates.mpr
      ⟨hi,by unfold Along; omega,adj_symm adj⟩)⟩
  let dec (i : Idx w) : DecidablePred (right i) := fun j => by
    unfold right
    infer_instance
  change (∑ i ∈ support f p, ((support f p).filter (right i)).card) =
    ∑ i ∈ hs w, ((hs w).filter (right i)).card
  calc
    _ = ∑ i ∈ support f p, ((hs w).filter (right i)).card := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      ext j
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨sub h.1,h.2⟩,fun h => ⟨(cover i j (sub hi) h.1 h.2).2,h.2⟩⟩
    _ = _ := by
      apply Finset.sum_subset sub
      intro i hi out
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨h,a⟩ := Finset.mem_filter.mp hj
      exact out (cover i j hi h a).1

theorem small_support (f : Fold w) :
    ∃ s ⊆ hs w, s.card ≤ 5 * minority w + 2 ∧ marked f s = f.score := by
  obtain ⟨p,hp,e⟩ : ∃ p : ℕ, p < 2 ∧ (color w p).card = minority w := by
    unfold minority
    by_cases h : (color w 0).card ≤ (color w 1).card
    · exact ⟨0,by decide,(min_eq_left h).symm⟩
    · exact ⟨1,by decide,(min_eq_right (le_of_not_ge h)).symm⟩
  refine ⟨support f p,support_sub f p,?_,support_score f p hp⟩
  have := support_size f p hp
  have := f.minority_bound
  omega

/-- Uniform search over a fixed number of marks suffices even with
unboundedly many H residues of the more frequent parity. -/
theorem exact_of_marked (pick : Solver)
    (search : ∀ (w : Word) (s : Finset (Idx w)), s ⊆ hs w →
      s.card ≤ 5 * (cutoff - 1) + 2 → ∀ f : Fold w, marked f s ≤ (pick w).score) :
    ExactSmall pick := by
  intro w _ h
  obtain ⟨s,sub,size,eq⟩ := small_support (best_exists w).choose
  exact eq.symm.le.trans (search w s sub (by omega) _)

end CubicHP.Ratio
