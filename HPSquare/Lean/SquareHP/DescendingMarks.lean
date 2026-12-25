module

public import SquareHP.PassSegments

/-! Rotate a complete numbered section from east to south. Its row
    offsets become the transverse offsets of the descending lanes. -/
@[expose] public section
namespace SquareHP.Draw

def southbound (x y : ℤ) (p : Site) : Site := (x+p.2-2,y-p.1)

theorem Ribbon.toSouth {c v a b S} (R : Ribbon c v a b S) (x y : ℤ) :
    Ribbon c (imageTable (southbound x y) v) a b (imageRegions (southbound x y) S) := by
  apply R.carry
  · intro p q e
    simp only [southbound,Prod.mk.injEq] at e
    exact Prod.ext (by omega) (by omega)
  intro p q h
  have := unit_cases h
  apply neighbor
  dsimp only [southbound]
  omega

end SquareHP.Draw

namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance) {i r : ℕ} {p : Site}

def markIn (i : ℕ) := A.plan.marksStart 10 (A.start i)
def markOut (i : ℕ) := A.plan.marksEnd 10 (A.start i)
def markDrop : ℤ := A.s.wNat + 118*52
def turnMark (i : ℕ) (x y : ℤ) := southbound x (y+A.plan.axisX 10 (A.markIn i))
def markSites (i : ℕ) (x y : ℤ) :=
  imageRegions (A.turnMark i x y) (A.plan.used 10 (A.markIn i) (A.markOut i))
def markTable (i : ℕ) (x y : ℤ) :=
  imageTable (A.turnMark i x y) (point (A.plan.timer 10))

theorem mark_before (i : ℕ) : A.markOut i = A.lead i := rfl

theorem south_marks (i : ℕ) (x y : ℤ) :
    Ribbon (A.plan.timer 10) (A.markTable i x y) (A.markIn i) (A.markOut i) (A.markSites i x y) :=
  (A.plan.marks_ribbon A.scaled Size.Plan.mobileBlock (A.start i)).toSouth _ _

theorem mark_extent (m : i ∈ A.stock.I) :
    (A.plan.axisX 10 (A.markOut i):ℤ) = A.plan.axisX 10 (A.markIn i)+A.markDrop := by
  have a := A.catalog.range i m
  have v : A.start i ≤ A.plan.size.countF 10 := by change _ ≤ A.s.groups; omega
  rw [markOut,markIn,A.plan.marks_length v]
  rw [show A.plan.size.pitch 10 = 3 by rfl,show A.plan.size.wNat = A.s.wNat by rfl]
  unfold markDrop
  omega

theorem mark_ends (m : i ∈ A.stock.I) (x y : ℤ) (r : ℕ) :
    A.markTable i x y r (A.markIn i) = (x+r-2,y) ∧
    A.markTable i x y r (A.markOut i) = (x+r-2,y-A.markDrop) := by
  have t := A.mark_extent m
  unfold Size.Plan.axisX at t
  simp only [markTable,imageTable,Function.comp_apply,turnMark,southbound,point,
    Size.Plan.axisX,Prod.mk.injEq]
  exact ⟨⟨trivial,by omega⟩,trivial,by omega⟩

theorem south_bounds (m : i ∈ A.stock.I) (hr : r ≤ 4) {x y : ℤ}
    (hit : A.markSites i x y r p) :
    x-A.s.slack < p.1 ∧ p.1 < x+A.s.slack ∧ y-A.markDrop ≤ p.2 ∧ p.2 ≤ y := by
  obtain ⟨q,w,rfl⟩ := hit
  have d := A.plan.marks_strip A.scaled Size.Plan.mobileBlock (j := A.start i) hr w
  have g := A.plan.mark_band (l := 10) (j := A.start i) hr w
  have u := A.mark_extent m
  have := A.s.slack_lower
  have := A.s.big
  unfold Size.Plan.markBand at g
  rw [show A.plan.size = A.s by rfl] at g
  unfold Size.Plan.stripAt at d
  unfold turnMark southbound
  unfold markOut markIn at *
  dsimp only
  omega

end SquareHP.Rails.Instance
