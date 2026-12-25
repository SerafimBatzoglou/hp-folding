module

public import HP3D.DepthPayment

/-! The tangent correction follows directly from the quadratic for independent shifts of straight rows. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

def transverse (k : ℕ) (p : ℕ → ℝ) :=
  2*(∑ i ∈ range (k+1), p i ^ 2) + ∑ i ∈ range k, p i * p (i+1)

def totalEdges (k : ℕ) (p : ℕ → ℝ) := transverse k p + 3/2*p 0 ^ 2

def invoice (t : Key) (n : ℝ) (p : ℕ → ℝ) :=
  t.across n (n-p (t.k-1)) (p t.k) (∑ i ∈ range (t.k-1), (n-p i)) (n-p 0) (n-p 1)

theorem tangent (t : Key) (q h u v : ℝ) :
    t.bonus 1 q h u v ≤ 2*q^2+2*h^2-q*h+2*u^2+3*v^2 := by
  unfold Key.bonus
  linarith only [sq_nonneg (q-h/4-t.lam/2),sq_nonneg (h-t.μ/2),
    sq_nonneg (u-t.ν/2),sq_nonneg (v-t.ξ/2)]

theorem pair_sum (p : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, p i*p (i+1)) =
      n-2*(∑ i ∈ range n, (1-p i))+(1-p 0)-(1-p n)+
        ∑ i ∈ range n, (1-p i)*(1-p (i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ,ih,Nat.cast_succ]
    ring

theorem squares (p : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, p i^2) =
      n-2*(∑ i ∈ range n, (1-p i)) + ∑ i ∈ range n, (1-p i)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ,ih,Nat.cast_succ]
    ring

theorem retained {p : ℕ → ℝ} {n : ℕ} (e : 2 ≤ n)
    (h : ∀ i, p i ≤ 1) (m : p 0 ≤ p 1) :
    2*(1-p 0)^2+3*(1-p 1)^2 ≤
      2*(∑ i ∈ range n, (1-p i)^2) + ∑ i ∈ range n, (1-p i)*(1-p (i+1)) := by
  have a := sum_le_sum_of_subset_of_nonneg (range_mono e)
    (f:=fun i => (1-p i)^2) (fun i _ _ => sq_nonneg _)
  have b := sum_le_sum_of_subset_of_nonneg (range_mono (show 1 ≤ n by omega))
    (f:=fun i => (1-p i)*(1-p (i+1)))
    (fun i _ _ => mul_nonneg (sub_nonneg.mpr (h i)) (sub_nonneg.mpr (h _)))
  simp [sum_range_succ] at a b
  linarith only [a,b,mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr (h 1))]

end

end HP3D.Profile.Runs.Depth
