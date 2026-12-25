module

public import CubicHP.Deficit

/-! Feasibility and approximation ratios for the unrestricted objective. -/
@[expose] public section
namespace CubicHP

def line (w : Word) : Fold w where
  pos i := (i.val,0,0)
  unique := by
    intro i j h
    apply Fin.ext
    have h₁ : (i.val : ℤ) = j.val := congrArg Prod.fst h
    omega
  step := by
    intro i j a
    have h : (j.val : ℤ) - i.val = 1 := by omega
    change ((j.val : ℤ) - i.val, (0 : ℤ)-0, (0 : ℤ)-0) ∈ dirs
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

theorem Approx.budget {w : Word} {f : Fold w} {a b : ℕ} (h : Approx f a b)
    (cap : Capped w) (witness : Fold w) :
    b * f.deficit ≤ b * witness.deficit + a * (4*(hs w).card) := by
  have w1 := Nat.mul_le_mul_left b witness.le_optimum
  have w2 := w1.trans h.2
  rw [Nat.add_mul] at w2
  have wf := congrArg (b * ·) (f.degree_budget cap)
  have ww := congrArg (b * ·) (witness.degree_budget cap)
  have af := Nat.mul_le_mul_left a (f.score_le cap)
  rw [Nat.mul_add,← Nat.mul_assoc b 2,Nat.mul_comm b 2,Nat.mul_assoc 2 b] at wf ww
  rw [← Nat.mul_assoc a 2,Nat.mul_comm a 2,Nat.mul_assoc 2 a] at af
  rw [← Nat.mul_assoc a 4,Nat.mul_comm a 4,Nat.mul_assoc 4 a]
  omega

end CubicHP
