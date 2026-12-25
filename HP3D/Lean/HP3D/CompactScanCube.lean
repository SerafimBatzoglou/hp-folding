module

public import HP3D.CompactScanForms
public import HP3D.WideSquares

/-! Certify a pure cubic and one linear reward per unordered pair using packed coefficients. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Scan

abbrev Gain := ℕ → ℕ → HP3D.Wide.Tensor.Form

def unit (i : ℕ) : HP3D.Wide.Tensor.Form := fun j => if i = j then 1 else 0

namespace Cube
open HP3D.Wide.Tensor

def pair (G : Gain) (i j : ℕ) : HP3D.Wide.Tensor.Table :=
  if i ≤ j then [((unit i,unit j,G i j),1)] else []

def row (n : ℕ) (G : Gain) (i : ℕ) := (List.range n).flatMap (pair G i)

def fees (n : ℕ) (G : Gain) := (List.range n).flatMap (row n G)

theorem basis {n i : ℕ} (h : i < n) (p : ℕ → ℝ) : HP3D.Wide.Tensor.value n p (unit i) = p i := by
  simp [HP3D.Wide.Tensor.value,unit,mul_ite,mem_range.mpr h]

theorem sum_poly (n : ℕ) (p : ℕ → ℝ) (t : ℕ → HP3D.Wide.Tensor.Table) (m : ℕ) :
    polynomial n p ((List.range m).flatMap t) = ∑ i ∈ range m, polynomial n p (t i) := by
  induction m with
  | zero => simp [polynomial]
  | succ m ih =>
    rw [List.range_succ,List.flatMap_append,poly_append,ih,sum_range_succ]
    simp

theorem evaluate (n : ℕ) (p : ℕ → ℝ) (G : Gain) :
    polynomial n p (fees n G) = triangle n p (fun i j => HP3D.Wide.Tensor.value n p (G i j)) := by
  unfold fees triangle
  rw [sum_poly]
  apply sum_congr rfl
  intro i hi
  rw [row,sum_poly]
  apply sum_congr rfl
  intro j hj
  simp only [pair]
  split <;> simp [polynomial,monomial,basis (mem_range.mp hi),basis (mem_range.mp hj)]

def baseValue (n : ℕ) (p : ℕ → ℝ) (s : ℕ) (t : HP3D.Wide.Tensor.Table) :=
  polynomial n p t/s

def reward (n : ℕ) (p : ℕ → ℝ) (s : ℕ) (G : Gain) : Kernel :=
  fun i j => HP3D.Wide.Tensor.value n p (G i j)/s

theorem lower {k n s : ℕ} {p : ℕ → ℝ} {t : HP3D.Wide.Tensor.Table} {G : Gain}
    {f : ℕ → Form} {d : List Deduction} {u : List Square}
    (pass : squared k n (t ++ fees n G) f d u) (nn : ∀ i, 0 ≤ p i)
    (valid : ∀ i, 0 ≤ HP3D.Wide.Tensor.value n p (f i)) :
    0 ≤ baseValue n p s t + triangle n p (reward n p s G) := by
  have a := square_bound pass nn valid
  rw [poly_append,evaluate] at a
  have h := div_nonneg a (Nat.cast_nonneg (α:=ℝ) s)
  simp only [baseValue,reward,triangle,div_eq_mul_inv,add_mul,sum_mul,ite_mul,zero_mul,mul_assoc] at h ⊢
  exact h

end Cube

end Scan

end
end HP3D.Profile.Compact
