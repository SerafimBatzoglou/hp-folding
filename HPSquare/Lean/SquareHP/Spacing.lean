module

public import SquareHP.AxisMeet
public import SquareHP.Signed
import Mathlib.Tactic.Linarith

/-! Quantitative separation of all retained origins, including different
    lists, in the same arbitrary fold. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan.Cluster
variable {P : Plan} {f : Fold P.word} {low : 672*(P.size.ceiling-f.score) < P.size.mobile}
  {l r j k : ℕ} {h : Program.Block l} {g : Program.Block r} (C : P.Cluster f low h j)
  (E : P.Cluster f low g k) (scale : P.Scaled) (ne : l = r → j ≠ k)
include C E scale ne

theorem distance :
    (P.z l j : ℤ)+P.z r k - 10*(P.cut l j+P.cut r k) <
      supDist (P.origin f l j) (P.origin f r k) := by
  obtain ⟨pos,_,wide⟩ := scale.active_bounds h C.valid
  obtain ⟨pos',_,wide'⟩ := scale.active_bounds g E.valid
  have := scale.radius h C.valid
  have := scale.radius g E.valid
  exact (C.four scale).separate (E.four scale) pos pos' wide wide' (by omega) (by omega)
    (C.distinct E ne)

theorem relative :
    (2*P.size.K-5)*((P.z l j : ℤ)+P.z r k) <
      2*P.size.K*supDist (P.origin f l j) (P.origin f r k) := by
  have a := (scale.active_precise h C.valid).round.2.1
  have b := (scale.active_precise g E.valid).round.2.1
  have c := mul_lt_mul_of_pos_left (C.distance E scale ne)
    (show 0 < P.size.K by have := P.size.large_K; omega)
  unfold cut at c
  linarith only [a,b,c]

end SquareHP.Rails.Size.Plan.Cluster
