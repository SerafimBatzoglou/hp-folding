module

public import SquareHP.GuardTimes

/-! Read the times of the two global brackets on a rail. Keep their
    guard offsets explicit until the total time and first origin are known. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
variable (P : Plan)

def liftZ (l : ℕ) : ℤ := if l = 4 then 25*P.Z else 125*P.Z

def station (j : ℕ) : ℤ :=
  if j = 0 then 500*P.Z else if j = 1 then 900*P.Z
  else if j = 2 then (P.S:ℤ)-900*P.Z else (P.S:ℤ)-500*P.Z

structure RailClock (l a b : ℕ) : Prop where
  block : Program.Block l
  rail : l ≠ 10
  len : b < P.word.length
  left : (P.link l:ℤ) ≤ (P.beginCore l:ℤ)-a ∧
    (P.beginCore l:ℤ)-a ≤ P.link l + P.size.ordinaryMass
  right : (P.link l:ℤ) ≤ (b:ℤ)-P.endCore l ∧
    (b:ℤ)-P.endCore l ≤ P.link l + P.size.ordinaryMass

variable {l a b : ℕ}

theorem bracket_clock (f : Fold P.word) {x y : P.program.Entry f} (U : P.program.Brackets f x y)
    (h : Program.Block l) (rail : l ≠ 10) :
    P.RailClock l (P.program.post f x (l+2)).val.val (P.program.post f y (l+2)).val.val := by
  let p := P.program.post f x (l+2)
  let q := P.program.post f y (l+2)
  have t := h.range
  have u : P.program.lineNo p = l+2 := (P.program.aligned f).row _ U.first _ (by omega) (by omega)
  have v : P.program.lineNo q = l+2 := (P.program.aligned f).row _ U.last _ (by omega) (by omega)
  have g : P.program.loc p < P.size.guards/2 := U.left _ (by omega)
  have k : P.size.width (l+2) - P.size.guards/2 ≤ P.program.loc q := U.right _ (by omega)
  have m := P.program.loc_bound q
  rw [v,h.width P.size _ (by omega) (by omega)] at m
  rw [h.width P.size _ (by omega) (by omega)] at k
  have i := P.begin_time h g
  have e := P.size.bounds l
  have pos := P.size.lower
  have anchor : 0 < P.size.guards := by unfold guards anchor; omega
  have z := P.end_time h (i := P.program.loc q) (by rw [P.finish_eq h]; omega) m
  have d := P.guard_eq
  refine ⟨h,rail,q.val.isLt,?_,?_⟩
  · rw [P.center_time h u]
    unfold ordinaryMass
    omega
  · rw [P.center_time h v]
    unfold ordinaryMass
    omega

theorem link_bounds (h : Program.Block l) (rail : l ≠ 10) :
    200*(P.Z:ℤ) + P.liftZ l + 1000*P.size.wNat ≤ P.link l ∧
    (P.link l:ℤ) ≤ 200*P.Z + P.liftZ l + 5000*P.size.wNat := by
  unfold Program.Block at h
  unfold link liftZ
  split_ifs <;> omega

namespace RailClock
variable {P} (C : P.RailClock l a b)
include C

theorem total (H : P.Scaled) :
    (P.S:ℤ)+2*P.liftZ l ≤ (b:ℤ)-a ∧
    (b:ℤ)-a ≤ P.S+2*P.liftZ l+6*P.wallMargin := by
  have := H.wall_size
  have := P.size.weight_margin
  have := P.core_time C.block C.rail
  have := P.link_bounds C.block C.rail
  have := C.left
  have := C.right
  omega

end RailClock
end SquareHP.Rails.Size.Plan
