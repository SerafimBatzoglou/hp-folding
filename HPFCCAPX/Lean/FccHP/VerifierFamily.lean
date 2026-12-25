module

public import FccHP.VerifierSize

/-! A single FCC word supplies witnesses for an arbitrary feasible prefix of a family of circuits. -/
@[expose] public section
namespace FccHP.Verifier
open Iterate Protect
variable {V I X Y : Type} {n t N : ℕ}

variable {k L u : ℕ} {lengths gates : Fin k → ℕ}
  (C : ∀ i, Circuit (lengths i) (gates i))

def work (L n t : ℕ) := (2*budget t n)^Iterate.exponent L * budget t n

def scale (k L u : ℕ) := Graded.parameter k (Test.target (2*4) (32*L)) u

def bound (lengths gates : Fin k → ℕ) (L u : ℕ) :=
  Test.coefficient k (2*4) (scale k L u) * ((∑ i, work L (gates i) (lengths i))+1)^4

theorem output (h : 0 < k) (pos : ∀ i, 0 < lengths i) (big : Compare.target 16 ≤ L) (u : ℕ) :
    Iterate.Output (fun i => (C i).source) (fun i => (C i).accept) L u :=
  Iterate.family h pos (fun i => (C i).exact_source (pos i)) big u

theorem word_cost (pos : ∀ i, 0 < lengths i) (p : 0 < L) (u : ℕ) :
    Test.coefficient k (2*4) (scale k L u) * ((∑ i, ((C i).tests L).tests)+1)^4 ≤
      bound lengths gates L u := by
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_right
  exact Finset.sum_le_sum fun i _ => (Nat.le_add_left _ _).trans ((C i).tests_size (pos i) p)

def Recovery (r limit : ℕ) :=
  ∃ (w : Word) (decode : (ℕ → Site) → ∀ i, Option (Bits (lengths i))),
    w.length ≤ limit ∧
    ∀ f : Fold w,
      (∀ i x, decode f.coord i = some x → (C i).accept x = true) ∧
      ∀ a b, Approx f a b → 2^r*a ≤ 2*b →
        ∀ i, (∀ j ≤ i, Yes (C j).accept) →
          ∃ x, decode f.coord i = some x ∧ (C i).accept x = true
end FccHP.Verifier
