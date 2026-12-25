module
public import TriAPX.RowScale

/-! Sufficient conditions using the schedule with every local
disk replaced by a straight width. No bypass length is assumed. -/
@[expose] public section
namespace TriAPX
variable {w : Word} {f : Fold w} {D : RoofData f} {C : Chord D.pair}
  {E R M m e x y : ℤ}

structure Timetable (B : RowTests C e m) (E R M x y : ℤ) where
  T : ℤ
  q : ℤ
  cells : ℤ
  lift : ℤ
  width : ℤ
  sizes : RowScale E R M m T q cells lift e
  localWidth : 0 ≤ width ∧ width ≤ e
  count : B.n ≤ 49
  placement : Placed D C E R x y
  lower : D.pair.onReturn D.patch.2
  reg : D.cycle.Registered D.time E R
  scale : Scale E R (ceilRoot (E*R))
  length : B.nominal width C.y.1 C.x.2 ≤ x-y+6*M+overhead q T cells lift e

namespace Timetable
variable {B : RowTests C e m} (A : Timetable B E R M x y) {s : ℕ} (tail : Tailed w s)

theorem cost {H : ℤ}
    (h : B.nominal A.width C.y.1 C.x.2 ≤ x-y+2*M+H+overhead A.q A.T A.cells A.lift e)
    (tail : Tailed w s) :
    100000*(C.clock B.skips C.x.2 - (x-y) - 2*M + 20*E) ≤ 100000*H+M := by
  have u := B.error tail A.count A.localWidth B.outside.1 B.outside.2
  have v := A.sizes.budget A.scale.minimum
  rw [abs_le] at u
  unfold Chord.clock
  omega

def journey (tail : Tailed w s) : Journey D E R M m where
  C := C
  K := B.skips
  x := x
  y := y
  d := ceilRoot (E*R)
  T := A.T
  q := A.q
  placed := A.placement
  scale := A.scale
  lower := A.lower
  reg := A.reg
  sizes := A.sizes.toFloorScale
  large := A.sizes.huge A.scale.minimum
  length := by
    have := A.length
    have := A.cost (H := 4*M) (by omega) tail
    omega

theorem short (h : B.nominal A.width C.y.1 C.x.2 ≤ x-y+2*M+overhead A.q A.T A.cells A.lift e) :
    (A.journey tail).row.Short := by
  apply Journey.short
  have t := A.cost (H := 0) (by simpa only [add_zero] using h) tail
  rw [mul_zero,zero_add] at t
  exact t

theorem scheduled {i : Fin B.n} {c u : ℤ}
    (h : |100000*(B.nominal A.width C.y.1 (B.entry i) - (c-y) - 2*M) - u| ≤
      100000*overhead A.q A.T A.cells A.lift e) :
    (A.journey tail).due (B.entry i) c u := by
  have v := A.sizes.budget A.scale.minimum
  have := A.scale.minimum
  have p := B.error tail A.count A.localWidth B.outside.1 (B.free_entry i)
  change |100000*(B.skips.elapsed C.y.1 (B.entry i) - (c-y) - 2*M)-u| + 1000000*E ≤ M
  simp only [abs_eq_max_neg] at h p ⊢
  omega

end Timetable
end TriAPX
