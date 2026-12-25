module

public import HP3D.DepthSquare

/-! At all twelve depths the transverse quadratic and central interface suffice for the residual linear price at a common level distribution. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

theorem suffices_edges {t : Key} {p : ℕ → ℝ} (g : 3 ≤ t.k) (h : ∀ i, p i ≤ 1)
    (m : p 0 ≤ p 1) : invoice t 1 p ≤ totalEdges t.k p := by
  obtain ⟨n,e⟩ : ∃ n, t.k=n+1 := ⟨t.k-1,by omega⟩
  have u := retained (n:=n) (by omega) h m
  have v := tangent t (1-p n) (p (n+1)) (1-p 0) (1-p 1)
  rw [invoice,Key.across,totalEdges,transverse,e,Nat.add_sub_cancel,
    sum_range_succ _ (n+1),sum_range_succ _ n,sum_range_succ _ n,
    squares p n,pair_sum p n,Nat.cast_succ]
  linarith only [u,v,sq_nonneg (1-p 0)]

theorem invoice_add (t : Key) (n m : ℝ) (p q : ℕ → ℝ) :
    invoice t (n+m) (fun i => p i+q i) = invoice t n p + invoice t m q := by
  have d : (∑ i ∈ range (t.k-1), (n+m-(p i+q i))) =
      (∑ i ∈ range (t.k-1), (n-p i)) + ∑ i ∈ range (t.k-1), (m-q i) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (by intros; ring)
  simp only [invoice,d,Key.across,Key.bonus]
  ring

theorem invoice_mul (t : Key) (n m : ℝ) (p : ℕ → ℝ) :
    invoice t (n*m) (fun i => n*p i) = n * invoice t m p := by
  simp only [invoice,← mul_sub,← mul_sum,Key.across,Key.bonus]
  ring

theorem invoice_zero (t : Key) : invoice t 0 (fun _ => 0)=0 := by
  simpa using invoice_mul t 0 0 (fun _ => 0)

end

end HP3D.Profile.Runs.Depth
