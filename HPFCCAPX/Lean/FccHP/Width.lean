module

public import FccHP.NormalLine

/-! Quantitative first width theorem for every binary word and free fold. -/
@[expose] public section
namespace FccHP.Fold

variable {w : Word} {f : Fold w} {x d : Site} {R T : ℕ}

/-- Starting at x and looking along d, the end on the positive side is
one step away. The other end is one or two steps away. -/
def RunAt (f : Fold w) (d x : Site) :=
  f.Interior x ∧ f.Exit d (x+d) ∧
    (f.Exit (-d) (x-d) ∨ (f.Interior (x-d) ∧ f.Exit (-d) (x-d-d)))

theorem Parallel.run (a : f.Parallel R T d x) (lo : 2 ≤ R) (le : R ≤ T)
    (g : f.Interior x) (b : f.Exit d (x+d))
    (s : ∀ y ∈ box 1 x, y ∉ (prefixSeeds w 512).image f.pos) : f.RunAt d x := by
  refine ⟨g,b,?_⟩
  have e : Adj x (x-d) := by rw [sub_eq_add_neg]; exact adj_add (dir_neg a.normal) _
  have k := g.neighbor e
  have m := adj_box e
  by_cases i : (f.opps (x-d)).Nonempty
  · rcases a.next le (box_mono m (by omega)) k i with u|u
    · have l := u.2
      rw [sub_add_cancel] at l
      exact (l g.1).elim
    · exact .inl u
  · have h : f.Interior (x-d) := ⟨k,Finset.not_nonempty_iff_eq_empty.mp i⟩
    refine .inr ⟨h,?_⟩
    rcases a.exit_interior le h (s _ m)
        (fun _ t => box_mono (box_add m t) (by omega)) with j|j
    · rw [sub_add_cancel] at j
      exact (g.no_exit a.normal j).elim
    · rwa [← sub_eq_add_neg] at j

theorem center_run {i : Idx w} (a : Center i) (lo : 15390 ≤ R) (le : 6*(2*R+1) ≤ T)
    (out : f.pos i ∉ f.stripZone ((prefixSeeds w 512).image f.pos) R T) :
    ∃ d, f.Parallel R T d (f.pos i) ∧ f.RunAt d (f.pos i) := by
  obtain ⟨d,n,j⟩ := center_parallel a lo le out
  have p : f.Parallel R T d (f.pos i) := ⟨n,j⟩
  obtain ⟨c,g⟩ := stripZone_clean out
  have u := interior_of_center a c.here
  have s : ∀ y ∈ box 1 (f.pos i), y ∉ (prefixSeeds w 512).image f.pos :=
    fun _ l => g _ (box_mono l (by omega))
  rcases p.exit_interior (by omega) u (s _ (box_refl _ _))
      (fun _ l => box_mono l (by omega)) with h|h
  · exact ⟨d,p,p.run (by omega) (by omega) u h s⟩
  · exact ⟨-d,p.flip,p.flip.run (by omega) (by omega) u h s⟩

noncomputable def discarded (f : Fold w) (S : Finset (Idx w)) (R T : ℕ) :=
  Finset.univ.filter fun i => f.pos i ∈ f.stripZone (S.image f.pos) R T

theorem discard_bound (f : Fold w) (S : Finset (Idx w)) (R T : ℕ) :
    (f.discarded S R T).card * (T+1) ≤
      (f.deficit + S.card) * (2*R+200*T+211)^3 * (T+1) +
      288 * ((hs w).card * (24*R+13)) * (2*R+1)^3 := by
  have bd : (f.discarded S R T).card ≤ (f.stripZone (S.image f.pos) R T).card :=
    Finset.card_le_card_of_injOn f.pos (fun _ j => (Finset.mem_filter.mp j).2) f.unique.injOn
  have h := f.stripZone_bound (S.image f.pos) R T
  rw [Finset.card_image_of_injective _ f.unique] at h
  exact (Nat.mul_le_mul_right _ bd).trans h

noncomputable def stripDiscard (f : Fold w) (R T : ℕ) :=
  f.discarded (prefixSeeds w 512) R T

theorem stripDiscard_bound (f : Fold w) (R T : ℕ) :
    (f.stripDiscard R T).card * (T+1) ≤
      (f.deficit + (prefixSeeds w 512).card) * (2*R+200*T+211)^3 * (T+1) +
      288 * ((hs w).card * (24*R+13)) * (2*R+1)^3 :=
  f.discard_bound _ _ _

/-- A bound in word indices. The seed count is a function of the word
alone. Both alternatives give the two exterior white sites as well. -/
theorem width (f : Fold w) (R T : ℕ) (lo : 15390 ≤ R) (le : 6*(2*R+1) ≤ T) :
    ∃ E : Finset (Idx w),
      E.card * (T+1) ≤
        (f.deficit + (prefixSeeds w 512).card) * (2*R+200*T+211)^3 * (T+1) +
        288 * ((hs w).card * (24*R+13)) * (2*R+1)^3 ∧
      ∀ i : Idx w, Center i → i ∉ E →
        ∃ d, f.Parallel R T d (f.pos i) ∧ f.RunAt d (f.pos i) := by
  refine ⟨f.stripDiscard R T,f.stripDiscard_bound R T,?_⟩
  · intro i a m
    exact center_run a lo le (fun h => m (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

end FccHP.Fold
