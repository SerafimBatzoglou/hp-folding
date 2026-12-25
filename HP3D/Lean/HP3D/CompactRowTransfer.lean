module

public import HP3D.CompactRowSum

/-! Lift any validated integer combination of graph supports and affine slacks to the original flow. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace AuditRow
open HP3D.Wide

/-- A graph inequality, a nonnegative scale, and a nonnegative mixture of affine slacks. -/
structure Ticket where
  row : ℕ
  rate : ℕ
  bonus : Dual.Form

def test (k n rows : ℕ) (d : Vector.Matrix) (q : ℕ → Dual.Form) (u : Ticket) (b : Block) :=
  decide (u.row < rows) && positive u.bonus &&
    ((b.minus (scale u.rate (vector k n u.row d))).minus (mixture k n q u.bonus)).check k n

structure Ready (z : ℕ → ℝ) (rows : ℕ) (d : Vector.Matrix) (q : ℕ → Dual.Form) : Prop where
  pos : ∀ i, 0 ≤ z i
  mass : z 0 = 1
  graph : ∀ i < rows, 0 ≤ Vector.amount z i d
  affine : ∀ i, 0 ≤ Dual.amount z (q i)

theorem transfer {k n rows : ℕ} {z : ℕ → ℝ} {d : Vector.Matrix} {q : ℕ → Dual.Form}
    (p : Ready z rows d q) {b : Block} {v : ℝ} (a : Valid k n z b v) {u : Ticket}
    (h : test k n rows d q u b) : 0 ≤ v := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  have t := ((a.sub ((vector_valid u.row d).mul ↑u.rate)).sub
    (mixture_valid q u.bonus)).nonneg p.pos h.2
  have g := mul_nonneg (Nat.cast_nonneg (α:=ℝ) u.rate) (p.graph u.row h.1.1)
  have r := combination p.affine h.1.2
  rw [Int.cast_natCast] at t
  exact le_trans g (sub_nonneg.mp (le_trans r (sub_nonneg.mp t)))

end AuditRow
end
end HP3D.Profile.Compact
