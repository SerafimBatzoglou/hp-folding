module

public import HP3D.SkewDelete

/-! Sum the transverse links using independent shifts for all bands of one face, and select a single assignment at least as good as the mean. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
variable {n s W w : ℕ} {f : Bool} {F G : Fin n → List Bool} {a : Fin n → Fin s}
  {p δ : ℝ} {i : Fin n} {u : Site}

def credit (n W s : ℕ) (p δ : ℝ) :=
  ((n-1:ℕ):ℝ)*(2*(interior W s:ℝ)*(p^2-2*δ))

theorem refund [NeZero s] (r : ∀ i, Frequent p δ s (F i)) (l : ∀ i, W ≤ (F i).length)
    (u : 0 ≤ p ∧ p ≤ 1) (d : 0 ≤ δ) (w : ℕ) (f : Bool) :
    ∃ a : Fin n → Fin s, 2*((paid F:ℝ) + credit n W s p δ) ≤
      volume (missing F w f a) := by
  obtain ⟨I,next,c,g⟩ := Depth.neighbors n f
  let y (i : Fin n) (a : Fin n → Fin s) :=
    (links (cut F w f a i) (cut F w f a (next i)) : ℝ)
  have z (i : Fin n) (h : i ∈ I) :
      2*(interior W s:ℝ)*(p^2-2*δ) ≤ expect (y i) := by
    have t := g i h
    have ne : next i ≠ i := by intro e; rw [e] at t; omega
    have v := across (r i) (r (next i)) (l i) (l (next i)) u d ne (diagonal w f i) 10
    rw [show diagonal w f i+2=diagonal w f (next i) by unfold diagonal; rw [t]; ring] at v
    exact v
  have q := sum_le_sum z
  rw [sum_const,nsmul_eq_mul,c,← expect.sum] at q
  obtain ⟨a,e⟩ := Depth.earns_mean (fun a => ∑ i ∈ I, y i a)
  have k := q.trans e
  have v := account _ (cut_apart F w f a) g
  have x : 2*paid F ≤ ∑ i, volume (cut F w f a i) := by
    rw [paid,mul_sum]
    exact sum_le_sum fun i _ => within ..
  have t := Nat.cast_le (α:=ℝ) |>.mpr (le_trans (Nat.add_le_add_right x _) v)
  push_cast at t
  refine ⟨a,?_⟩
  unfold y at k
  unfold credit missing
  linarith only [t,k]

end

end HP3D.Profile.Runs.Skew
