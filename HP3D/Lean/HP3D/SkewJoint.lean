module

public import HP3D.SkewReserve

/-! Combine redemption on the two faces with the board inventory. The selected shifts work simultaneously with all the within-row pairs and all central contacts. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

variable {n s W w : ℕ} {f : Bool} {F G : Fin n → List Bool} {a : Fin n → Fin s}
  {p δ : ℝ} {i : Fin n} {u : Site}
variable {B P : ℕ}

def demand (F : Fin n → List Bool) := ∑ i, needed (F i)

theorem Ready.sufficient [NeZero s] (r : Ready B W w s p δ F) (h : Room n B P W w s)
    (q : 0 ≤ p ∧ p ≤ 1) (d : 0 ≤ δ) (f : Bool) :
    ∃ a : Fin n → Fin s, 2*demand F + 18*cost F ≤ 21*size F +
      (volume (missing F w f a):ℝ)+10*Sweep.noise n P B δ := by
  obtain ⟨a,u⟩ := refund r.uniform r.wide q d w f
  have t := r.cost_bound h q d
  have e : demand F = 21/2*size F - 9*(cost F:ℝ)+paid F+∑ i, tangent (F i) := by
    simp only [demand,needed,size,cost,paid,Nat.cast_sum,sum_add_distrib,
      sum_sub_distrib,← mul_sum]
  exact ⟨a,by rw [e]; linarith only [t,u]⟩

theorem Ready.wide_sum (r : Ready B W w s p δ F) : n*W ≤ size F := by
  simpa [size] using sum_le_sum (s:=univ) fun i _ => r.wide i

theorem joint [NeZero s] (r : Ready B W w s p δ F) (t : Ready B W w s p δ G)
    (h : Room n B P W w s) (q : 0 ≤ p ∧ p ≤ 1) (d : 0 ≤ δ) :
    ∃ a b : Fin n → Fin s, 2*(demand F+demand G) ≤
      (volume (both w F G a b):ℝ) + 300*Sweep.noise n P B δ := by
  obtain ⟨a,y⟩ := r.sufficient h q d false
  obtain ⟨b,z⟩ := t.sufficient h q d true
  have k := Nat.mul_le_mul_left n h.close
  rw [mul_left_comm,mul_comm n w,Nat.mul_add] at k
  have := r.wide_sum
  have := t.wide_sum
  have l : 4*(w*n)-(size F+size G) ≤ 2*(n*P) := by omega
  have c := deletion r.fit t.fit a b
  have u : 21*(size F+size G) + volume (missing F w false a) + volume (missing G w true b) ≤
      volume (both w F G a b)+18*(cost F+cost G)+54*(n*P)+252*B := by
    have := h.count
    have := h.bound
    omega
  have v := Nat.cast_le (α:=ℝ) |>.mpr u
  push_cast at v
  refine ⟨a,b,?_⟩
  unfold Sweep.noise at *
  linarith only [v,y,z,Nat.cast_nonneg (α:=ℝ) B,
    show 0 ≤ (n:ℝ)*P by positivity,show 0 ≤ δ*n*B by positivity]

end

end HP3D.Profile.Runs.Skew
