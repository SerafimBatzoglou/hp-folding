module

public import HP3D.SixReserve

/-! Uniform scales exist at each fixed small tolerance, even when the sample itself varies along the limiting filter. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts Pads
noncomputable section
namespace Sweep

variable {M : Limit} {δ χ C : ℝ}

theorem length_eq (t : Sample) : t.len=2*(t.n*t.width) := by
  rw [t.width_span]
  unfold Sample.len Sample.span arity
  ring

theorem scales (S : Supply M χ C) (a : 0 < δ) (b : δ ≤ 1/1000) :
    ∀ᶠ t in M.net, 40 ≤ t.n ∧ 10 ≤ δ*t.n ∧
      ∃ L P W w s, Scale t t.width L P W w s ∧ (P:ℝ) ≤ 10*δ*t.width := by
  have g := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp M.grows
  filter_upwards [S.regular.1.long a,Parse.dense S,tendsto_atTop.mp M.grows 40,
    tendsto_atTop.mp g (10/δ)] with t u v h z
  have k : 10 ≤ δ*t.n := by rw [mul_comm,← div_le_iff₀ a]; exact z
  let d := ⌊δ*t.width⌋₊
  let L := t.width-20*d
  let H := ⌊(L:ℝ)*χ⌋₊
  obtain ⟨p,q,r⟩ := reserve (d:=d) k a b t.width_span rfl
  have y : t.n ≤ t.span := Nat.le_mul_of_pos_right _ t.mpos
  have l : 980*d ≤ L := by unfold L; omega
  have j : 3*d ≤ H := center S.dense l
  have e : L+2*(10*d)=t.width := by unfold L; omega
  have long : t.span ≤ L := by omega
  refine ⟨h,k,L,10*d,H-2*d,H+4*d,2*t.span+4,⟨by omega,e,long,le_rfl,by omega,
    by omega,by omega,?_,fun i f => v i L f⟩,?_⟩
  · intro i f
    exact width_bounds a (by omega) (by omega) S.dense rfl rfl (u i L f long)
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left r (by norm_num)

end Sweep
end

end Tiles

end HP3D.Profile.Runs
