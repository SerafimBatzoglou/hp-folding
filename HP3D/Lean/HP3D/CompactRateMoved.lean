module

public import HP3D.CompactRateCells

/-! Preserve the scale while shifting the linear columns into the upper triangular matrix. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Rate
open HP3D.Profile.Compact.Scan
open HP3D.Profile.Compact.Pattern
open HP3D.Wide AuditRow
def direct (iso : Bool) (L : Cells) : Cells := fun i a => traceSum (L i) (direction iso a) 15

def offset (iso : Bool) (axis h : ℕ) (L : Cells) : Cells :=
  fun i j => traceSum (direct iso L i) (fun a => shift axis h a j) (routes iso)

def partialRow (iso : Bool) (axis h : ℕ) (D L : Cells) : Cells := fun i j =>
  if i < 10 then
    (if j < 10 ∧ i ≤ j then AuditRow.scale 200 (D i j) else blank).plus (offset iso axis h L i j)
  else blank

def shifted (iso : Bool) (axis h : ℕ) (D L : Cells) : Cells :=
  let r := partialRow iso axis h D L
  fun i j => (r i j).plus (if i = j then blank else r j i)

variable {k n : ℕ} {z : ℕ → ℝ} {M : ℝ} {L D : Cells} {l d : Kernel}

theorem direct_ok (iso : Bool) (y : Scaled k n z M L l) :
    Scaled k n z M (direct iso L) (directional (basis iso) l) := by
  intro i a
  have v := trace_valid (N:=1) (f:=direction iso a) (y:=basis iso a) (y i)
    (fun j => (one_mul _).symm) 15
  rw [mul_one] at v
  have eq : contract 15 (l i) (basis iso a) = directional (basis iso) l i a :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rwa [eq] at v

theorem partial_ok (iso : Bool) (axis h : ℕ) (x : Scaled k n z M D d) (y : Scaled k n z M L l) :
    Scaled k n z (M*200) (partialRow iso axis h D L) (half fun i j => focus d i j +
      Pattern.route (routes iso) axis (h/200) (directional (basis iso) l i) j) := by
  intro i j
  have r := trace_valid (y:=fun a => represent axis (h/200) a j)
    (direct_ok iso y i) (fun a => shift_real axis h a j) (routes iso)
  have u : AuditRow.Valid k n z (if j < 10 ∧ i ≤ j then AuditRow.scale 200 (D i j) else blank)
      (M*200*focus d i j) := by
    unfold focus
    split
    · convert (x i j).mul 200 using 1
      push_cast
      ring
    rw [mul_zero]
    exact AuditRow.zero
  unfold partialRow half
  split
  · rw [mul_add]
    exact u.add r
  rw [mul_zero]
  exact AuditRow.zero

theorem shifted_ok (iso : Bool) (axis h : ℕ) (x : Scaled k n z M D d) (y : Scaled k n z M L l) :
    Scaled k n z (M*200) (shifted iso axis h D L) (adjusted iso axis (h/200) d l) := by
  intro i j
  have t := partial_ok iso axis h x y
  simp only [shifted,adjusted,Pattern.move,foldPair,mul_add]
  split
  · rw [mul_zero]
    exact (t i j).add AuditRow.zero
  exact (t i j).add (t j i)

end Rate
end
end HP3D.Profile.Compact
