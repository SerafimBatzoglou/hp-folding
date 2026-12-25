module

public import CubicHP.ClipBlocks

/-! Delete the first surplus light blocks, then the first
unprotected survivor at or after the middle. All choices are by
prefix counts so they can be queried by the rank algorithms. -/
@[expose] public section
namespace CubicHP.Ratio.Arm.Clip
noncomputable section
open scoped Classical

def surplus (xs : Tags) (l : ℕ) := blocks xs - (2*l+1)
def skip (xs : Tags) (l i : ℕ) := light xs i ∧ tally (light xs) i < surplus xs l
def chosen (xs : Tags) (l i : ℕ) := ¬skip xs l i
def eligible (xs : Tags) (l i : ℕ) :=
  chosen xs l i ∧ l ≤ tally (chosen xs l) i ∧ ¬lock xs i
def turn (xs : Tags) (l : ℕ) := tally.locate (eligible xs l) (blocks xs) 0
def retain (xs : Tags) (l i : ℕ) := chosen xs l i ∧ i ≠ turn xs l
def src (xs : Tags) (l : ℕ) := tally.locate (retain xs l) (blocks xs)

variable {xs : Tags} {i j l : ℕ}

theorem complementary (p : ℕ → Prop) (n : ℕ) :
    tally p n + tally (fun j => ¬p j) n = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tally.step,tally.step]
    by_cases h : p n <;> simp [h] <;> omega

theorem away {p q : ℕ → Prop} {n : ℕ} (h : ∀ i < n, p i → q i) :
    tally p n ≤ tally q n := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨a,h i (Finset.mem_range.mp a) b⟩

theorem Safe.skip_count (a : Safe xs l) :
    tally (skip xs l) (blocks xs) = surplus xs l := by
  have := a.lights
  unfold skip
  rw [tally.quota]
  unfold surplus
  omega

theorem Safe.chosen_count (a : Safe xs l) :
    tally (chosen xs l) (blocks xs) = 2*l+1 := by
  have t : tally (skip xs l) (blocks xs) + tally (chosen xs l) (blocks xs) = blocks xs :=
    complementary _ _
  rw [a.skip_count,surplus] at t
  have := a.room
  omega

theorem Safe.turn_spec (a : Safe xs l) :
    turn xs l < blocks xs ∧ eligible xs l (turn xs l) ∧
    tally (eligible xs l) (turn xs l) = 0 := by
  apply tally.locate_spec
  let p := chosen xs l
  let q := fun i => l ≤ tally p i
  have half : tally (fun i => p i ∧ q i) (blocks xs) = l+1 := by
    have t := tally.split p (fun i => tally p i < l) (blocks xs)
    rw [tally.quota,show tally p (blocks xs) = 2*l+1 from a.chosen_count] at t
    simp only [not_lt] at t
    change tally (fun i => p i ∧ l ≤ tally p i) _ = _
    omega
  have h := tally.split (fun i => p i ∧ q i) (lock xs) (blocks xs)
  have le : tally (fun i => (p i ∧ q i) ∧ lock xs i) (blocks xs) ≤ tally (lock xs) (blocks xs) :=
    away fun _ _ x => x.2
  have z : tally (fun i => (p i ∧ q i) ∧ ¬lock xs i) (blocks xs) ≤
      tally (eligible xs l) (blocks xs) :=
    away fun _ _ x => ⟨x.1.1,x.1.2,x.2⟩
  have := a.locks
  omega

theorem Safe.retained (a : Safe xs l) :
    tally (retain xs l) (blocks xs) = 2*l := by
  obtain ⟨x,y,_⟩ := a.turn_spec
  have t := tally.split (chosen xs l) (fun i => i = turn xs l) (blocks xs)
  have u : tally (fun i => chosen xs l i ∧ i = turn xs l) (blocks xs) = 1 := by
    rw [tally.sum]
    rw [Finset.sum_eq_single_of_mem (turn xs l) (Finset.mem_range.mpr x)]
    · rw [ite_eq_left ⟨y.1,rfl⟩]
    · intro j _ h; exact ite_eq_right fun e => h e.2
  rw [u,a.chosen_count] at t
  change 2*l+1 = 1 + tally (retain xs l) (blocks xs) at t
  omega

theorem Safe.spec (a : Safe xs l) (h : i < 2*l) :
    src xs l i < blocks xs ∧ retain xs l (src xs l i) ∧
    tally (retain xs l) (src xs l i) = i :=
  tally.locate_spec (a.retained.symm ▸ h : i < tally (retain xs l) (blocks xs))

theorem Safe.strict (a : Safe xs l) (x : i < j) (h : j < 2*l) :
    src xs l i < src xs l j := by
  have y := (a.spec (x.trans h)).2.2
  have z := (a.spec h).2.2
  by_contra! e
  have := tally.mono (retain xs l) e
  omega

theorem Safe.before (a : Safe xs l) (h : i < l) : src xs l i < turn xs l := by
  have e := a.turn_spec.2.1.2.1
  have t : tally (chosen xs l) (turn xs l) = tally (retain xs l) (turn xs l) :=
    tally.congr fun _ k => ⟨fun b => ⟨b,k.ne⟩,fun b => b.1⟩
  have x := (a.spec (by omega : i < 2*l)).2.2
  by_contra! u
  have := tally.mono (retain xs l) u
  omega

/-- If the turn has not already skipped a whole block, the first
block on the second track is protected and can supply three sites. -/
theorem Safe.middle (a : Safe xs l) (p : 0 < l) :
    src xs l (l-1)+2 ≤ src xs l l ∨ lock xs (src xs l l) := by
  have x := a.before (show l-1 < l by omega)
  obtain ⟨_,⟨b,c⟩,q⟩ := a.spec (by omega : l < 2*l)
  by_cases u : turn xs l < src xs l l
  · exact Or.inl (by omega)
  right
  by_contra z
  have v : eligible xs l (src xs l l) := by
    have le : tally (retain xs l) (src xs l l) ≤ tally (chosen xs l) (src xs l l) :=
      away fun _ _ h => h.1
    exact ⟨b,by omega,z⟩
  have := tally.before (show src xs l l < turn xs l by omega) v
  rw [a.turn_spec.2.2] at this
  omega

theorem Safe.inverse (a : Safe xs l) (h : i < 2*l) :
    src xs l i+1 = src xs l (i+1) ∨ ¬retain xs l (src xs l i+1) := by
  by_cases e : retain xs l (src xs l i+1)
  · left
    have := (a.spec h).1
    by_cases u : src xs l i+1 < blocks xs
    · have t := tally.locate_tally u e
      rw [tally.step,(a.spec h).2.2,ite_eq_left (a.spec h).2.1] at t
      exact t.symm
    have q : i+1 = 2*l := by
      by_contra! b
      have := a.strict (by omega : i < i+1) (by omega)
      have := (a.spec (by omega : i+1 < 2*l)).1
      omega
    unfold src
    rw [tally.locate_end (by rw [a.retained]; omega : tally (retain xs l) (blocks xs) ≤ i+1)]
    change src xs l i+1 = _
    omega
  exact Or.inr e

theorem pull_sum (p : ℕ → Prop) (f : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range (tally p n), f (tally.locate p n j) =
      ∑ i ∈ Finset.range n, if p i then f i else 0 := by
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun j _ => tally.locate p n j)
  · intro j hj
    obtain ⟨a,b,_⟩ := tally.locate_spec (Finset.mem_range.mp hj : j < tally p n)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr a,b⟩
  · intro i hi j hj eq
    have x := (tally.locate_spec (Finset.mem_range.mp hi : i < tally p n)).2.2
    have y := (tally.locate_spec (Finset.mem_range.mp hj : j < tally p n)).2.2
    exact x.symm.trans ((congrArg (tally p) eq).trans y)
  · intro i hi
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
    exact ⟨tally p i,Finset.mem_range.mpr (tally.before (Finset.mem_range.mp a) b),
      tally.locate_tally (Finset.mem_range.mp a) b⟩
  · intro _ _; rfl

theorem Safe.selection (a : Safe xs l) :
    (∑ i ∈ Finset.range (blocks xs), worth xs i) ≤
      (∑ i ∈ Finset.range (2*l), worth xs (src xs l i)) + 22*surplus xs l + 86 := by
  have e := pull_sum (retain xs l) (worth xs) (blocks xs)
  rw [a.retained] at e
  have z : (∑ i ∈ Finset.range (blocks xs), if i = turn xs l then 86 else 0) = 86 := by
    simp [a.turn_spec.1]
  have u := a.turn_spec.2.1.2.2
  have t : (∑ i ∈ Finset.range (blocks xs), 22 * (if skip xs l i then 1 else 0)) =
      22*surplus xs l := by rw [← Finset.mul_sum,← tally.sum,a.skip_count]
  unfold src
  rw [e,← t,← z,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  by_cases v : skip xs l j
  · have := small a.ready v.1
    rw [ite_eq_left v]
    omega
  by_cases w : j = turn xs l
  · subst j
    have := normal a.ready u
    rw [ite_eq_left (rfl : turn xs l = turn xs l)]
    omega
  rw [ite_eq_left (show retain xs l j from ⟨v,w⟩)]
  omega

end
end CubicHP.Ratio.Arm.Clip
