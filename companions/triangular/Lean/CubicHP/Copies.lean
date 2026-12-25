module

public import CubicHP.UnionPacking
public import Mathlib.Algebra.BigOperators.Fin

/-! Number edges by threshold, then by copy, then by edge within
    the copy. The vertex tag includes both the threshold and the copy. -/
@[expose] public section
namespace CubicHP.Threshold

variable {J : ℕ} {s : Fin J → ℕ}
abbrev Copy (r : ℕ) (s : Fin J → ℕ) := Σ i, Fin (count r s i)

def serial (r : ℕ) (s : Fin J → ℕ) :
    (Σ a : Copy r s, Fin (s a.1)) ≃ Fin (total r s) :=
  (Equiv.sigmaAssoc (fun i (_ : Fin (count r s i)) => Fin (s i))).trans
    ((Equiv.sigmaCongrRight (fun i =>
      (Equiv.sigmaEquivProd (Fin (count r s i)) (Fin (s i))).trans finProdFinEquiv)).trans
      (finSigmaFinEquiv (n := weight r s)))

def combine (r : ℕ) (G : ∀ i, Graph (s i)) :
    Bundle (Copy r s) (fun a => s a.1) (total r s) where
  graph a := G a.1
  number := serial r s
  label a := Nat.pair a.1.val a.2.val
  distinct := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    obtain ⟨e,f⟩ := Nat.pair_eq_pair.mp h
    obtain rfl := Fin.ext (show i.val = j.val from e)
    obtain rfl := Fin.ext (show a.val = b.val from f)
    rfl

theorem copy_size (r : ℕ) (s : Fin J → ℕ) :
    (∑ a : Copy r s, s a.1) = total r s := by
  rw [Fintype.sum_sigma]
  simp [total,weight]

theorem copy_degree {Δ : ℕ} (r : ℕ) (G : ∀ i, Graph (s i))
    (deg : ∀ i, (G i).degreeBound Δ) : (combine r G).union.degreeBound Δ :=
  (combine r G).degree fun a => deg a.1

end CubicHP.Threshold
