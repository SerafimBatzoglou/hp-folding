module

public import SquareHP.PairSweep
public import Mathlib.Data.List.ProdSigma

/-! Finite local tests on singletons and ordered pairs. Only one
    piece is inspected on the diagonal. -/
@[expose] public section
namespace SquareHP.Strip
variable (n : ℕ → ℕ) (r : ℕ → ℕ → ℤ) (p : ℕ → ℕ → Site) (v : ℕ → Site) (Q Z e : ℤ)

def test (i k : ℕ) : Prop :=
  if i = k then
    v i ∈ dirs ∧
    (∀ j ∈ Finset.range (n i-1),
      p i (j+1) = shift (p i j) (v i) (r i j + r i (j+1))) ∧
    (∀ j ∈ Finset.range (n i), Fits Q Z e (r i j) (p i j))
  else
    ∀ j ∈ Finset.range (n i), ∀ l ∈ Finset.range (n k),
      r i j+r k l-e ≤ supDist (p i j) (p k l)

instance (i k : ℕ) : Decidable (test n r p v Q Z e i k) := by
  unfold test Fits
  infer_instance

variable {n r p v Q Z e} {I D : Finset ℕ}

theorem Packing.test_ok (G : Packing I D n r p v Q Z e)
    (i) (m : i ∈ I) (u : i ∉ D) (k) (h : k ∈ I) (w : k ∉ D) :
    test n r p v Q Z e i k := by
  unfold test
  split
  · refine ⟨G.unit i m u,?_,fun j b => G.fits i m u j (Finset.mem_range.mp b)⟩
    intro j b
    have := Finset.mem_range.mp b
    exact G.step i m u j (by omega)
  rename_i ne
  exact fun j a l b => G.apart i m u k h w ne j (Finset.mem_range.mp a) l (Finset.mem_range.mp b)

theorem Packing.of_test (sub : D ⊆ I) (t : ∀ i ∈ I, i ∉ D → ∀ k ∈ I, k ∉ D →
    test n r p v Q Z e i k) : Packing I D n r p v Q Z e := by
  have diagonal (i) (m : i ∈ I) (u : i ∉ D) := t i m u i m u
  simp only [test,↓reduceIte,Finset.mem_range] at diagonal
  refine ⟨sub,fun i m u => (diagonal i m u).1,?_,fun i m u => (diagonal i m u).2.2,?_⟩
  · intro i m u j b
    exact (diagonal i m u).2.1 j (by omega)
  intro i m u k h w ne
  simpa only [test,ite_eq_right ne,Finset.mem_range] using t i m u k h w

end SquareHP.Strip

namespace SquareHP.Sweep

def pairs (b : ℕ) := (List.range b) ×ˢ (List.range b)

theorem mem_pairs {b i j : ℕ} : (i,j) ∈ pairs b ↔ i < b ∧ j < b := by
  simp only [pairs,List.mem_product,List.mem_range]

end SquareHP.Sweep
