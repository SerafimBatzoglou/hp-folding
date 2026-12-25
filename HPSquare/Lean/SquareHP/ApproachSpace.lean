module

public import SquareHP.DescendingMarks

/-! The two adjustment rectangles and the rotated marks all belong to
    the object's own pass on its eastern descent, clear of its body. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Draw

theorem short_drop (A : Instance) : 0 < A.markDrop ∧ A.markDrop < A.s.unitZ := by
  have := A.s.big
  have := A.s.slack_gap
  have := A.s.slack_lower
  have : 1000*A.s.lambdaZ ≤ A.s.unitZ := A.fixed.scale.fine
  unfold markDrop
  omega

namespace Assignment
variable {A : Instance} (P : A.Assignment) {i r : ℕ} {p : Site}

def shaft (i : ℕ) (p : Site) :=
  P.visitR i-A.s.lambdaZ/16 ≤ p.1 ∧ p.1 ≤ P.visitR i+A.s.lambdaZ/16 ∧
  93*A.s.unitZ ≤ p.2 ∧ p.2 ≤ 99*A.s.unitZ

theorem shaft_clear (m : i ∈ A.objects) (u : P.shaft i p) :
    P.PassRegion (A.s.visitAt i) p ∧ ¬P.topRegion i p := by
  have a := P.room_across m
  have b := A.s.pass_position (A.visit_bound m)
  have := A.s.slack_gap
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  have l : 1000*A.s.lambdaZ ≤ A.s.unitZ := A.fixed.scale.fine
  have := P.levels i
  unfold shaft visitR at u
  constructor
  · apply P.visit_run m
    · unfold visitL; omega
    · unfold visitR; omega
    · omega
    omega
  unfold topRegion
  omega

theorem shaft_marks (m : i ∈ A.objects) (hr : r ≤ 4)
    (u : A.markSites i (P.visitR i) (96*A.s.unitZ) r p) :
    P.shaft i p ∧ 95*A.s.unitZ < p.2 ∧ p.2 ≤ 96*A.s.unitZ := by
  have := A.south_bounds (Strip.Inventory.small_mem m) hr u
  have := A.short_drop
  have := A.s.slack_gap
  unfold shaft
  omega

def downFan (i : ℕ) (first : Bool) (p : Site) : Site :=
  (P.visitR i+p.1,(if first then 99 else 94)*A.s.unitZ-p.2)

theorem shaft_fan {n f} (g : Five A.s.quarterZ A.s.depth n f) (i : ℕ)
    (r : Fin 5) {t : ℕ} (h : t ≤ n r) (first : Bool) :
    let p := P.downFan i first (f r t)
    P.shaft i p ∧ (if first then 98*A.s.unitZ ≤ p.2 else p.2 ≤ 94*A.s.unitZ) := by
  have := A.s.rectangle r g h
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  have := A.s.lambda_fine
  cases first <;> simp only [shaft,downFan,Bool.false_eq_true,↓reduceIte] <;> omega

end Assignment
end SquareHP.Rails.Instance
