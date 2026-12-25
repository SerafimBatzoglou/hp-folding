module

public import HP3D.DepthDue

/-! A finite inequality on a parsed input interval. Only the transverse and central levels are left to cover the explicitly stated residual. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

theorem list_due (j : ℕ) (l : List ℕ) :
    ((l.map (charge j)).sum:ℝ)/131072 ≤
    (((l.filterMap (pick j)).map Block.net).sum:ℤ) +
      ((l.filterMap (pick j)).map (owed (key j))).sum := by
  induction l with
  | nil => simp
  | cons m l ih =>
    have d := spec j m
    cases f : pick j m with
    | none =>
      rw [f,CoversPrice] at d
      simpa only [List.filterMap_cons,f,List.map_cons,List.sum_cons,d.1,zero_add] using ih
    | some b =>
      rw [f,CoversPrice] at d
      have e := div_le_div_of_nonneg_right (Int.cast_le (R:=ℝ) |>.mpr d.2)
        (show (0:ℝ) ≤ 131072 by norm_num)
      rw [price_eq (member j) b,Int.cast_natCast] at e
      simp only [List.filterMap_cons,f,List.map_cons,List.sum_cons,Nat.cast_add,Int.cast_add,add_div]
      linarith only [e,ih]

theorem payment {j : ℕ} (hj : j < 12) {s : Row (key j).k} {a : Gaps}
    (e : s.blocks = sequenceOf j a) (x z : ℤ) :
    2*(income (Bid.variableDepth j).money a + s.word.length) ≤
      (volume (s.sites x z):ℝ)+2*(s.paid+(positives s.word:ℝ))+
      4*((key j).k+1:ℝ)+2*(s.blocks.map (owed (key j))).sum := by
  have u := list_due j (sizes 1 a)
  unfold sequenceOf at e
  rw [← e,← income_eq j hj] at u
  have g := Int.cast_le (R:=ℝ) |>.mpr (s.within x z)
  push_cast at g u
  linarith only [g,u]

end

end HP3D.Profile.Runs.Depth
