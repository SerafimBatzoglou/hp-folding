module
public import TriAPX.FixedGap

/-! The number of thresholds may depend on the requested ratio.
Fixing the ratio bounds the exponent, while the program stays uniform. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack Finset
variable {U V R : Type} {k : U → R} {x : U → Tape} {n m : U → ℕ}

def ParameterBound {U R : Type} (k : U → R) (n : U → ℕ) :=
  ∀ r, ∃ d, ∀ u, k u = r → n u ≤ d

theorem ParameterBound.pull (h : ParameterBound k n) (f : V → U) :
    ParameterBound (fun w => k (f w)) (fun w => n (f w)) := by
  intro r
  obtain ⟨d,l⟩ := h r
  exact ⟨d,fun _ => l _⟩

theorem ParameterBound.mono (h : ParameterBound k n) (e : ∀ u, m u ≤ n u) :
    ParameterBound k m := by
  intro r
  obtain ⟨d,l⟩ := h r
  exact ⟨d,fun u h => (e u).trans (l u h)⟩

theorem ParameterBound.power (h : ParameterBound k n) (a : Count k x m)
    (b : Count k x n) (p : ∀ u, 0 < m u) :
    Count k x (fun u => m u ^ n u) := by
  apply Scale.powers a b p
  intro r
  obtain ⟨d,t⟩ := h r
  obtain ⟨P,e⟩ := a.bound r
  refine ⟨P^d, fun u v => ?_⟩
  rw [Polynomial.eval_pow]
  exact (Nat.pow_le_pow_right (p u) (t u v)).trans (Nat.pow_le_pow_left (e u v) _)

def Counts {U R : Type} (k : U → R) (x : U → Tape) {n : U → ℕ}
    (b : ∀ u, Fin (n u) → ℕ) :=
  ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, Fin (n (f w))),
    Fast (fun w => k (f w)) z (fun w => x (f w)) →
    Count (fun w => k (f w)) z (fun w => (j w).val) →
    Count (fun w => k (f w)) z (fun w => b (f w) (j w))

namespace Counts
variable {b : ∀ u, Fin (n u) → ℕ} (h : Counts k x b)
include h

theorem pull {f : V → U} {z : V → Tape}
    (src : Fast (fun w => k (f w)) z (fun w => x (f w))) :
    Counts (fun w => k (f w)) z (fun w => b (f w)) :=
  fun W g y j t => h W (f ∘ g) y j (t.trans (src.pull g))

theorem atIndex (j : ∀ u, Fin (n u)) (p : Count k x (fun u => (j u).val)) :
    Count k x (fun u => b u (j u)) := h U id x j (.refl _ _) p

theorem sum (a : Count k x n) : Count k x (fun u => ∑ j, b u j) := tally a b h

end Counts
end TriAPX.Program
