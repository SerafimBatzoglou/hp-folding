module

public import HP3D.DepthSetup

/-! Sum the individual payments over a face and account for its actual positive gaps once. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

variable {t : Sample} {j B M P W w s : ℕ} {χ V δ : ℝ} {p : ℕ → ℝ}
  {a b : Gaps} {f : Bool}
variable {F G : Fin t.n → Row (key j).k}

theorem Setup.subtotal (h : Setup (j:=j) t F f χ V p δ B M P W w s b)
    (a : Fin t.n → Fin s) :
    t.n*(2*((M:ℝ)*V+B)) ≤ rowSum F f a + 2*(pay F+(positives b:ℝ)) +
      t.n*(2*M*(χ*totalEdges (key j).k p))+t.n*fee (key j).k M P t.span δ := by
  have g (i : Fin t.n) : 2*((M:ℝ)*V+B) ≤
      (volume (line F f a i):ℝ) + 2*((F i).paid+(positives (scheduled F f i):ℝ)) +
      2*M*(χ*totalEdges (key j).k p)+fee (key j).k M P t.span δ := by
    rw [scheduled,(Parse.oriented ..).2.1]
    exact h.priced i _ _
  have v := sum_le_sum (s:=univ) fun i _ => g i
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at v
  have e : (∑ i, (positives (scheduled F f i):ℝ)) ≤ positives b := by
    exact_mod_cast h.slots.positives_le
  rw [rowSum,pay,Nat.cast_sum]
  linarith only [v,e]

end

end HP3D.Profile.Runs.Depth
