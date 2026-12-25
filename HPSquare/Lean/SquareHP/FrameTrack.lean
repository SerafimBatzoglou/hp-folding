module

public import SquareHP.SmallSpans

/-! Name the five interior sections and the two terminals of one
    frame in input order. The physical bars depend on the direction. -/
@[expose] public section
namespace SquareHP.Strip

structure Track where
  Z : ℤ
  x : ℤ
  y : ℤ
  z : ℤ
  p : ℕ → Site
  v : Site

namespace Track
variable (B : Track)

def rad := frameRad B.Z B.x B.y B.z
def width := frameWidth B.Z B.x B.y B.z
def part := segment B.rad B.p B.v
def span := B.part 0 9 (30*B.Z)
def core := B.part 1 8 (30*B.Z)
def bar (j : ℕ) (b : ℤ) := B.part j j b
def slot (j : ℕ) (t : ℤ) := B.part j (j+1) (30*B.Z+t)
def first := B.slot 1 B.x
def second := B.slot 4 B.y
def third := B.slot 7 B.z
def endBar (side : Bool) :=
  B.bar (if B.v.1 = 1 then (if side then 9 else 0) else (if side then 0 else 9)) (44*B.Z)
def divider (side : Bool) :=
  B.bar (if B.v.1 = 1 then (if side then 6 else 3) else (if side then 3 else 6)) (38*B.Z)

structure Drawn (Q e : ℤ) : Prop where
  pos : 0 < B.Z
  small : 7*e < 2*B.Z
  one : Label B.Z B.x
  two : Label B.Z B.y
  three : Label B.Z B.z
  chain : Tangent 10 B.rad B.p B.v Q B.Z e

structure BarInfo (s : Section) (r : ℤ) : Prop where
  used : s.Covered 10 B.rad B.p
  level : s.y = B.span.y
  size : r ≤ s.radius
  length : 2*r ≤ s.hi-s.lo

structure SlotInfo (s : Section) (t : ℤ) : Prop where
  used : s.Covered 10 B.rad B.p
  level : s.y = B.span.y
  within : s.Within B.core 0
  size : 30*B.Z+t ≤ s.radius
  length : s.hi-s.lo = 120*B.Z+4*t

namespace Drawn
variable {B} {Q e : ℤ} (H : B.Drawn Q e)
include H

theorem lower (j : ℕ) : 30*B.Z ≤ B.rad j := by
  have := H.one.lower
  have := H.two.lower
  have := H.three.lower
  have := H.pos
  unfold rad frameRad
  split_ifs <;> omega

theorem full : Horizontal B.v ∧ Projection 10 B.rad B.p B.span Q e (30*B.Z) B.width := by
  have h : 688*B.Z ≤ B.width := (frame_range H.one H.two H.three).1
  have := H.small
  have := H.pos
  exact H.chain.whole (by decide) (by decide) (frame_width _ _ _ _) (by omega) H.lower

theorem tall : B.span.Frame B.Z e := by
  have t := H.chain.fits 0 (by decide)
  have a : B.rad 0 = 44*B.Z := rfl
  rw [a] at t
  have := H.full.2.level
  have := H.full.2.size
  unfold Fits at t
  unfold Section.Frame
  omega

theorem short : B.core.hi-B.core.lo ≤ 513*B.Z := by
  have := H.pos
  have u := H.one.upper
  have v := H.two.upper
  have w := H.three.upper
  unfold core part
  rw [H.chain.length H.full.1 (by decide) (by decide)]
  norm_num [extent,Finset.sum_range_succ,rad,frameRad]
  omega

end Drawn
end Track
end SquareHP.Strip
