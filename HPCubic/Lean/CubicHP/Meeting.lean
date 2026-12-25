module

public import CubicHP.Markers

/-! Locate the first crossing and choose the closer of its two cuts,
breaking ties toward the later cut as in every.meet. -/
@[expose] public section
namespace CubicHP.Ratio
noncomputable section

namespace Meeting
open Circle Suffix

def crossed (s t : ℕ → ℕ) (N i : ℕ) := t (N-i) ≤ s i
def first (s t : ℕ → ℕ) (N : ℕ) := tally.locate (crossed s t N) (N+1) 0
def earlier (s t : ℕ → ℕ) (N i : ℕ) :=
  0 < i ∧ t (N-(i-1)) - s (i-1) < s i - t (N-i)

open scoped Classical in
def choose (s t : ℕ → ℕ) (N : ℕ) :=
  let i := first s t N
  if earlier s t N i then i-1 else i

variable {s t : ℕ → ℕ} {N i : ℕ} {w : Word}

theorem crossing (a : t 0 = 0) (s : ℕ → ℕ) (N : ℕ) :
    first s t N ≤ N ∧ crossed s t N (first s t N) ∧
    ∀ j < first s t N, s j < t (N-j) := by
  have h := tally.before (p := crossed s t N) (j := N+1) (Nat.lt_succ_self N)
    (by simp [crossed,a])
  obtain ⟨b,c,d⟩ := tally.locate_spec (show 0 < tally (crossed s t N) (N+1) by omega)
  refine ⟨Nat.le_of_lt_succ b,c,fun j l => ?_⟩
  by_contra! e
  have g := tally.before (p := crossed s t N) l e
  unfold first at g
  omega

theorem jump (l : Scan (primary w) (size w) s) (r : Scan (opposite w) (size w) t)
    (a : i < size w) :
    s (i+1) + t (size w-i) ≤ s i + t (size w-(i+1)) + 227 := by
  let j := size w-1-i
  have b : j < size w := by unfold j; omega
  have h : opposite w j ↔ ¬primary w i := switch a
  rw [show size w-i = j+1 by unfold j; omega,show size w-(i+1) = j by unfold j; omega]
  by_cases e : primary w i
  · have := l.single a e
    have := r.increase b
    omega
  · have := r.single b (h.mpr e)
    have := l.increase a
    omega

theorem near (l : Scan (primary w) (size w) s) (r : Scan (opposite w) (size w) t) :
    let n := size w
    let a := choose s t n
    a ≤ n ∧ s a ≤ t (n-a) + 113 ∧ t (n-a) ≤ s a + 113 := by
  let i := first s t (size w)
  obtain ⟨b,c,h⟩ := crossing r.zero s (size w)
  change i ≤ size w at b
  change t (size w-i) ≤ s i at c
  change ∀ j < i, s j < t (size w-j) at h
  simp only [choose,show first s t (size w) = i from rfl]
  by_cases z : i = 0
  · rw [z,l.zero] at c
    split <;> simp only [z,Nat.zero_sub,l.zero] <;> omega
  have a := h (i-1) (by omega)
  have u := jump l r (show i-1 < size w by omega)
  rw [show i-1+1 = i by omega] at u
  split <;> rename_i e <;> unfold earlier at e <;> omega

end Meeting
end
end CubicHP.Ratio
