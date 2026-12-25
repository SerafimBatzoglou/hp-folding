module

public import CubicHP.PermutationWalk
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! For commuting projections, splitting a function splits the sum
    of all projected energies exactly. Count the fixing directions of each piece. -/
@[expose] public section
namespace CubicHP.Mix

variable {V A : Type} [Fintype V] [Fintype A]

structure Projections (P : A → (V → ℚ) → (V → ℚ)) : Prop where
  keep : ∀ i f, balanced f → balanced (P i f)
  zero : ∀ i, P i 0 = 0
  sub : ∀ i f g, P i (f-g) = P i f - P i g
  idem : ∀ i f, P i (P i f) = P i f
  commute : ∀ i j f, P i (P j f) = P j (P i f)
  split : ∀ i f, energy (P i f) + energy (f-P i f) = energy f

variable {P : A → (V → ℚ) → (V → ℚ)} (h : Projections P)

omit [Fintype A] in
theorem inherited (a i : A) (f : V → ℚ) (h : Projections P)
    (done : P i f = f ∨ P i f = 0) :
    (P i (P a f) = P a f ∨ P i (P a f) = 0) ∧
    (P i (f-P a f) = f-P a f ∨ P i (f-P a f) = 0) := by
  rw [h.sub,h.commute]
  rcases done with d|d <;> simp [d,h.zero]

def total (P : A → (V → ℚ) → (V → ℚ)) (f : V → ℚ) :=
  ∑ i, energy (P i f)

include h in
theorem split_total (a : A) (f : V → ℚ) :
    total P (P a f) + total P (f-P a f) = total P f := by
  unfold total
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [h.sub,h.commute i a,h.split]

def fixed [DecidableEq (V → ℚ)] (P : A → (V → ℚ) → (V → ℚ)) (f : V → ℚ) :=
  Finset.univ.filter (fun i => P i f = f)

variable [DecidableEq (V → ℚ)] {r : ℕ}
theorem count_total (f : V → ℚ) (done : ∀ i, P i f = f ∨ P i f = 0) :
    total P f = (fixed P f).card * energy f := by
  have e (i) : energy (P i f) = if P i f = f then energy f else 0 := by
    split
    · rename_i h
      rw [h]
    · rename_i bad
      rw [(done i).resolve_left bad,energy_zero]
  simp only [total,e,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,fixed]

include h in
theorem projection_bound (cap : ∀ f, balanced f → f ≠ 0 → (fixed P f).card ≤ r)
    {f : V → ℚ} (zeroSum : balanced f) : total P f ≤ r * energy f := by
  classical
  suffices aux : ∀ S : Finset A, ∀ g, balanced g →
      (∀ i ∉ S, P i g = g ∨ P i g = 0) → total P g ≤ r * energy g from
    aux Finset.univ f zeroSum (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro g mean0 done
    rw [count_total g (fun i => done i (Finset.notMem_empty _))]
    by_cases z : g = 0
    · simp [z]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cap g mean0 z)) (nonneg g)
  | @insert a S _ ih =>
    intro g mean0 done
    have first := h.keep a g mean0
    have second : balanced (g - P a g) := by
      unfold balanced at *
      simp [Finset.sum_sub_distrib,mean0,first]
    rw [← split_total h a g,← h.split a g,mul_add]
    apply add_le_add
    · apply ih _ first
      intro i hi
      by_cases e : i = a
      · subst i; exact .inl (h.idem ..)
      exact (inherited a i g h (done i (by simp [hi,e]))).1
    · apply ih _ second
      intro i hi
      by_cases e : i = a
      · subst i; exact .inr (by rw [h.sub,h.idem,sub_self])
      exact (inherited a i g h (done i (by simp [hi,e]))).2

end CubicHP.Mix
