module

public import HP3D.DepthPositive

/-! Normalize the occupancy rates by the width rate. Comparisons of finite occupied counts pass to the same limiting filter. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
open Posts

structure Rates (L : Limit) (j : ℕ) (χ : ℝ) (p : ℕ → ℝ) : Prop where
  pos : 0 < χ
  width : Regular L (fun a => (stream j a).length) χ
  level : ∀ i, Regular L (fun a => layer (stream j a) i) (χ*p i)
  prob : ∀ i, 0 ≤ p i ∧ p i ≤ 1
  mono : p 0 ≤ p 1

variable {L : Limit} {j : ℕ} {V : ℝ}

theorem compare {a b : Gaps → ℝ} {x y : ℝ} (u : Regular L a x)
    (v : Regular L b y) (p : ∀ d, a d ≤ b d) : x ≤ y :=
  le_of_tendsto_of_tendsto' u.limit v.limit fun t => div_le_div_of_nonneg_right (p _) t.len_pos.le

theorem rates (e : j < 12) (v : Regular L (income (Bid.variableDepth j).money) V)
    (d : L.Q < V) : ∃ χ p, Rates L j χ p := by
  obtain ⟨χ,g⟩ := length_rate L j
  have q := positive_width e v d g
  choose f h using height_rate L j
  refine ⟨χ,fun i => f i/χ,q,g,?_,?_,?_⟩
  · intro i
    rw [mul_div_cancel₀ _ q.ne']
    exact h i
  · intro i
    have a := compare (Regular.zero L) (h i) (by intros; positivity)
    have b := compare (h i) g (fun _ => Nat.cast_le.mpr List.countP_le_length)
    exact ⟨div_nonneg a q.le,(div_le_one q).mpr b⟩
  exact div_le_div_of_nonneg_right (compare (h 0) (h 1) (fun a =>
    Nat.cast_le.mpr (ordered (Key.data (member j)).1 (stream_valid j a)))) q.le

end

end HP3D.Profile.Runs.Depth
