module

public import HP3D.CompactPolarTest
public import HP3D.CompactScanCube

/-! Interpret an indexed cubic in the original flow coordinates through its mass formulas. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Polar
open HP3D.Wide AuditRow
open HP3D.Profile.Compact.Dual (amount)
structure Atom where
  w : ℤ
  i : ℕ
  j : ℕ
  k : ℕ

def asTensor (l : List Atom) : Tensor.Table :=
  l.map fun t => ((Scan.unit t.i,Scan.unit t.j,Scan.unit t.k),t.w)

def indexed (n : ℕ) (l : List Atom) :=
  l.all fun t => decide (t.i < n ∧ t.j < n ∧ t.k < n)

def substitute (X : ℕ → Dual.Form) (w : ℤ) (l : List Atom) : List Term :=
  l.map fun t => ⟨w*t.w,X t.i,X t.j,X t.k⟩

def times (w : ℤ) (ts : List Term) := ts.map fun t => { t with w := w*t.w }

theorem times_eval (z : ℕ → ℝ) (w : ℤ) (ts : List Term) :
    eval z (times w ts) = w*eval z ts := by
  induction ts with
  | nil => simp [times,eval]
  | cons t ts ih =>
    change eval z ({ t with w := w*t.w }::times w ts) = _
    rw [eval,eval,ih,Int.cast_mul]
    ring

theorem substitute_eval {n : ℕ} {z p : ℕ → ℝ} {X : ℕ → Dual.Form} {m : ℝ}
    (h : ∀ i < n, amount z (X i) = m*p i) (w : ℤ) {l : List Atom} (r : indexed n l) :
    eval z (substitute X w l) = w*m^3*Tensor.polynomial n p (asTensor l) := by
  induction l with
  | nil => simp [substitute,eval,asTensor,Tensor.polynomial]
  | cons t l ih =>
    simp only [indexed,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at r
    obtain ⟨⟨a,b,c⟩,u⟩ := r
    change eval z (⟨w*t.w,X t.i,X t.j,X t.k⟩::substitute X w l) =
      w*m^3*((t.w:ℝ)*Tensor.monomial n p (Scan.unit t.i,Scan.unit t.j,Scan.unit t.k) +
        Tensor.polynomial n p (asTensor l))
    rw [eval,ih u,Int.cast_mul,h _ a,h _ b,h _ c,Tensor.monomial,
      Scan.Cube.basis a,Scan.Cube.basis b,Scan.Cube.basis c]
    ring

end Polar
end
end HP3D.Profile.Compact
