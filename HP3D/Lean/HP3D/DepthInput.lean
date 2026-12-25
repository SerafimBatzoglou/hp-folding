module

public import HP3D.DepthPositives

/-! Common data for the two faces. Compare the width charge on a full interval with the width of the usable strip. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
open Parse

structure Input (t : Sample) (j : ℕ) (χ V : ℝ) (p : ℕ → ℝ) (δ : ℝ)
    (B M P W w s : ℕ) : Prop extends Scale t j χ V p δ B M P W w s where
  key_ok : j < 12
  rate : 0 < χ
  prob : ∀ i, 0 ≤ p i ∧ p i ≤ 1
  pos : 0 < δ
  small : δ ≤ 1
  dense : 100 ≤ (t.span:ℝ)*χ
  large : t.len=2*(t.n*B)
  exact_width : B=t.n*t.span
  accurate : ∀ i, i+M ≤ t.len → ∀ f,
    Quality j χ V p δ t.span (orient f (t.partWord i M))

variable {t : Sample} {j B M P W w s : ℕ} {χ V δ : ℝ} {p : ℕ → ℝ}
  {a b : Gaps} {f : Bool}

theorem Input.strip_bounds (h : Input t j χ V p δ B M P W w s) :
    (strip W w).card ≤ 2*B ∧
    (M:ℝ)*χ ≤ (strip W w).card + 2*(P:ℝ) + δ*B := by
  have y := h.high
  have r := h.layout
  have d := h.budget
  have b : 1 ≤ B := by have := h.positive; have := h.room; omega
  have z : 0+M ≤ t.len := by
    have := Nat.le_mul_of_pos_left B (show 0 < t.n by omega)
    have := h.large
    omega
  obtain ⟨u,v,l⟩ := h.active _ z false
  have e := (Parse.oriented false (t.partWord 0 M)).2.2.trans (t.size_part z)
  have c := stream_size j (orient false (t.partWord 0 M))
  have x := (abs_le.mp (h.accurate _ z false).1).1
  rw [e,← u.ready.width] at x
  rw [e,← u.ready.width] at c
  have := h.room
  rw [strip_length]
  refine ⟨by omega,?_⟩
  have o : (u.row.len:ℝ) ≤ ((2*W-w:ℕ):ℝ)+2*(P:ℝ) := by
    exact_mod_cast (show u.row.len ≤ 2*W-w+2*P by omega)
  linarith only [x,o,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show M ≤ B by omega)) h.pos.le]

end

end HP3D.Profile.Runs.Depth
