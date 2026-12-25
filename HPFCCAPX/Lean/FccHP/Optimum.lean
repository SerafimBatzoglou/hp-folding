module

public import FccHP.Model

/-! Feasibility and approximation ratios for the unrestricted objective. -/
@[expose] public section
namespace FccHP

def line (w : Word) : Fold w where
  pos i := (i.val,i.val,0)
  lattice := by intro i; unfold OnFCC; dsimp; omega
  unique := by
    intro i j h
    apply Fin.ext
    have h₁ : (i.val : ℤ) = j.val := congrArg Prod.fst h
    omega
  step := by
    intro i j a
    have h : (j.val : ℤ) - i.val = 1 := by omega
    change ((j.val : ℤ) - i.val, (j.val : ℤ) - i.val, (0 : ℤ)-0) ∈ dirs
    rw [h]
    decide

theorem score_bound {w : Word} (f : Fold w) :
    f.score ≤ (hs w).card * (hs w).card := by
  unfold Fold.score
  have b : ∀ i : Idx w, i ∈ hs w →
      ((hs w).filter fun j => i.val+1 < j.val ∧ Adj (f.pos i) (f.pos j)).card ≤ (hs w).card :=
    fun _ _ => Finset.card_filter_le _ _
  simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] using Finset.sum_le_sum b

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

end FccHP
