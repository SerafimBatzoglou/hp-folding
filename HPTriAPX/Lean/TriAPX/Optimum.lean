module

public import TriAPX.Blocks

/-! Feasibility and approximation ratios for the unrestricted objective. -/
@[expose] public section
namespace TriAPX

def line (w : Word) : Fold w where
  pos i := (i.val,0)
  avoid := by
    intro i j h
    apply Fin.ext
    have h₁ : (i.val : ℤ) = j.val := congrArg Prod.fst h
    omega
  step := by
    intro i j a
    have h : (j.val : ℤ) - i.val = 1 := by omega
    change ((j.val : ℤ) - i.val, (0 : ℤ)-0) ∈ dirs
    rw [h]
    decide

theorem score_bound {w : Word} (f : Fold w) :
    f.score ≤ (hs w).card * (hs w).card := by
  have b := Finset.card_le_card (show f.contacts ⊆ (hs w) ×ˢ (hs w) from
    fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1)
  simpa only [Fold.score,Finset.card_product] using b

/-- Translation freedom makes the space of walks infinite, but feasible
    scores are a nonempty bounded subset of the natural numbers. -/
theorem best_exists (w : Word) : ∃ best : Fold w, ∀ f : Fold w, f.score ≤ best.score := by
  suffices aux : ∀ k : ℕ, (∀ f : Fold w, f.score ≤ k) →
      ∃ best : Fold w, ∀ f : Fold w, f.score ≤ best.score from aux _ score_bound
  intro k bound
  induction k with
  | zero => exact ⟨line w,fun f => (bound f).trans (Nat.zero_le _)⟩
  | succ k ih =>
    by_cases h : ∃ f : Fold w, f.score = k+1
    · obtain ⟨b,e⟩ := h
      exact ⟨b,fun f => (bound f).trans e.ge⟩
    · exact ih fun f => Nat.le_of_lt_succ (lt_of_le_of_ne (bound f) (fun e => h ⟨f,e⟩))

noncomputable def optimum (w : Word) : ℕ := (best_exists w).choose.score

theorem Fold.le_optimum {w : Word} (f : Fold w) : f.score ≤ optimum w :=
  (best_exists w).choose_spec f

/-- In integral form, approximation factor at most 1 + a/b for b positive.
    If the optimum vanishes, every walk is correctly accepted. -/
def Approx {w : Word} (f : Fold w) (a b : ℕ) :=
  0 < b ∧ b * optimum w ≤ (b+a) * f.score

theorem optimum_attained (w : Word) : ∃ f : Fold w, f.score = optimum w :=
  ⟨(best_exists w).choose,rfl⟩

theorem optimum_blocks {w : Word} (cap : Isolated w) :
    2 * optimum w + (starts w).card ≤ 4 * (hs w).card :=
  (best_exists w).choose.score_blocks cap

def deficit {w : Word} (f : Fold w) : ℕ :=
  4 * (hs w).card - (2 * f.score + (starts w).card)

theorem deficit_eq {w : Word} (f : Fold w) (cap : Isolated w) :
    deficit f + 2 * f.score + (starts w).card = 4 * (hs w).card := by
  have := f.score_blocks cap
  unfold deficit
  omega

theorem Approx.budget {w : Word} {f : Fold w} {a b : ℕ} (h : Approx f a b)
    (cap : Isolated w) (witness : Fold w) :
    b * deficit f ≤ b * deficit witness + a * (4*(hs w).card) := by
  have w₁ := (Nat.mul_le_mul_left b witness.le_optimum).trans h.2
  rw [Nat.add_mul] at w₁
  have wf := congrArg (b * ·) (deficit_eq f cap)
  have ww := congrArg (b * ·) (deficit_eq witness cap)
  have af := Nat.mul_le_mul_left a (f.score_blocks cap)
  simp only [Nat.mul_add, ← Nat.mul_assoc b 2, Nat.mul_comm b 2, Nat.mul_assoc 2 b,
    ← Nat.mul_assoc a 2, Nat.mul_comm a 2, Nat.mul_assoc 2 a] at wf ww af
  omega

end TriAPX
