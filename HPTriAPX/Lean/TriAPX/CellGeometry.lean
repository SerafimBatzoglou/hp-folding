module
public import TriAPX.PhaseApproach

/-! Cell half-width and inner legs. Both sides will be constructed
inward, with the right route reversed for the final crossing. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions

structure Cell (P : Dimensions) where
  r : P.Lane
  j : ℤ
  high : Bool

def sx (c : ℤ) (right : Bool) (d : ℤ) := if right then c+d else c-d
def distX (c : ℤ) (right : Bool) (x : ℤ) := if right then x-c else c-x

theorem dist_sx (c d : ℤ) (b : Bool) : distX c b (sx c b d) = d := by
  cases b <;> simp [distX,sx]

theorem sx_dist (c x : ℤ) (b : Bool) : sx c b (distX c b x) = x := by
  cases b <;> simp [distX,sx]

namespace Cell
variable {P : Dimensions} (W : Cell P)

def c := W.j*P.step
def half (P : Dimensions) := P.step/4
def leg := half P-10*(W.r.i : ℤ)
def y := P.height W.r.i
def b := P.lift W.r.i
def mid := W.y + if W.high then W.b else 0
def height := if W.high then 3*P.m else P.layer
def outer (t : Bool) : Site := (sx W.c t (half P),W.y)
def portAt (t : Bool) : Site := (sx W.c t P.port,W.mid)

theorem scale :
    0 < P.port ∧ 20*P.port < P.step ∧ 0 ≤ W.b ∧ 2 ∣ W.b ∧
    P.step/8+2*W.b+10 < P.step/5 ∧ P.step/5 < W.leg ∧ W.leg < half P := by
  have h := W.r.valid.2.trans (Nat.le_succ _)
  have := P.detourRoom h
  have := P.liftBound h
  have := W.r.valid
  have := P.terminal
  have := P.room
  have := P.grid
  have := P.scaleSeparation
  have := P.tiny
  have := le_mul_of_one_le_right (show 0 ≤ (P.q : ℤ)+1 by omega) (show 1 ≤ P.m by omega)
  unfold leg half b
  omega

theorem near : 0 < P.port ∧ 20*P.port < P.step ∧ P.port < W.leg ∧
    P.step < 20*W.leg ∧ W.leg < half P := by have := W.scale; omega

theorem heightPos : 1 ≤ W.height := by
  have := P.tiny
  have := P.layerFit
  unfold height
  split <;> omega

def Side (d z : ℤ) : Prop :=
  P.port ≤ d ∧ d ≤ half P ∧
  (if W.high then
    (W.leg ≤ d ∧ z = W.y) ∨ (d = W.leg ∧ W.y ≤ z ∧ z ≤ W.y+W.b) ∨
    (d ≤ W.leg ∧ z = W.y+W.b)
  else z = W.y ∨ (P.step/8 ≤ d ∧ d ≤ P.step/5 ∧ z = W.y+1))

theorem ends {d z : ℤ} (h : W.Side d z) :
    (20*d ≤ P.step → z = W.mid) ∧ (d = half P → z = W.y) := by
  have room : 20*(P.step/8) > P.step ∧ P.step/5 < half P := by
    have := W.scale
    omega
  have l := W.near
  unfold Side at h
  unfold mid
  split_ifs at h ⊢ <;> omega

end Cell
end TriAPX.Patch.Dimensions
