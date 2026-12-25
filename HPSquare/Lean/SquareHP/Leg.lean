module

public import SquareHP.MobileTime
import Mathlib.Tactic.Linarith

/-! Convert separation and timing into a signed axis and a uniform
    221 Z/K error on a single mobile step. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
variable (P : Plan) (f : Fold P.word) (low : 672*(P.size.ceiling-f.score) < P.size.mobile)
  (h : Program.Block 10)

/-- Two consecutive retained origins joined by an internal movement. -/
structure Leg (j : ℕ) : Prop where
  first : P.Cluster f low h j
  last : P.Cluster f low h (j+1)
  move : P.internal j

namespace Leg
variable {P f low h} {j : ℕ} (L : P.Leg f low h j)
include L

theorem times :
    P.originTime 10 j < P.originTime 10 (j+1) ∧
    P.originTime 10 (j+1) < P.word.length ∧
    P.originTime 10 (j+1) - P.originTime 10 j = P.flight 10 j := by
  have a := P.origin_next h L.last.valid
  have b := P.mobile_time L.move
  exact ⟨by omega,P.valid_origin h L.last.valid,by omega⟩

theorem outside (S : P.Scaled) :
    P.reading j < supDist (P.origin f 10 j) (P.origin f 10 (j+1)) ∧
    P.reading (j+1) < supDist (P.origin f 10 (j+1)) (P.origin f 10 j) := by
  have a := L.first.distance L.last S (fun _ => by omega)
  have := S.active_bounds h L.first.valid
  have := S.active_bounds h L.last.valid
  rw [supDist_comm (P.origin f 10 (j+1))]
  unfold reading
  omega

theorem slack (S : P.Scaled) :
    (P.flight 10 j : ℤ) - supDist (P.origin f 10 j) (P.origin f 10 (j+1)) ≤ P.drift := by
  have a := L.first.relative L.last S (fun _ => by omega)
  have b := S.flight_margin L.move
  have c := (S.mobile j L.first.valid).2
  have d := (S.mobile (j+1) L.last.valid).2
  have u : (P.z 10 j:ℤ) ≤ 44*(P.Z:ℤ) := by change (↑(2*P.radii j):ℤ) ≤ _; omega
  have v : (P.z 10 (j+1):ℤ) ≤ 44*(P.Z:ℤ) := by
    change (↑(2*P.radii (j+1)):ℤ) ≤ _
    omega
  apply (Int.le_ediv_iff_mul_le (show 0 < P.size.K by have := P.size.large_K; omega)).mpr
  linarith only [a,b,u,v]

theorem bearing (S : P.Scaled) :
    ∃ v, Bearing (P.origin f 10 j) (P.origin f 10 (j+1)) v (P.flight 10 j) P.drift := by
  obtain ⟨v,u,e⟩ := advance_max (P.origin f 10 j) (P.origin f 10 (j+1))
  exact ⟨v,u,e,P.origin_le f h L.last.valid,by rw [e]; exact L.slack S⟩

end Leg
end SquareHP.Rails.Size.Plan
