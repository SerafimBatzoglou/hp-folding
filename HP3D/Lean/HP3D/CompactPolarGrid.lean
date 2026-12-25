module

public import HP3D.CompactPolarBase
public import HP3D.CompactRowMatrix
public import HP3D.CompactScanSmall

/-! Translate a rectangular family of priced linear forms to a single cubic. -/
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
def cells (m : ℕ) (a : ℕ → List Term) := (List.range m).flatMap a

theorem cells_eval (z : ℕ → ℝ) (m : ℕ) (a : ℕ → List Term) :
    eval z (cells m a) = ∑ i ∈ range m, eval z (a i) := by
  induction m with
  | zero => simp [cells,eval]
  | succ m ih =>
    unfold cells at *
    rw [List.range_succ,List.flatMap_append,append,ih,sum_range_succ]
    simp

def grid (m n : ℕ) (a b : ℕ → Dual.Form) (d : Scan.Rows) (w : ℤ) (pick : ℕ → ℕ → Bool) :=
  cells m fun i => cells n fun j =>
    if pick i j then [⟨w,a i,b j,d i j⟩] else []

def weighted (m n : ℕ) (x y : ℕ → ℝ) (F : Scan.Kernel) (pick : ℕ → ℕ → Bool) :=
  ∑ i ∈ range m, ∑ j ∈ range n, if pick i j then x i*y j*F i j else 0

theorem grid_eval {m n : ℕ} {z x y : ℕ → ℝ} {a b : ℕ → Dual.Form} {A B : ℝ}
    (l : ∀ i < m, amount z (a i) = A*x i) (r : ∀ j < n, amount z (b j) = B*y j)
    (d : Scan.Rows) (w : ℤ) (pick : ℕ → ℕ → Bool) {s : ℕ} (q : 0 < s) :
    eval z (grid m n a b d w pick) =
      w*A*B*(s*1000000000000:ℝ)*weighted m n x y (Scan.realize s d z) pick := by
  simp only [grid,cells_eval,weighted,mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  split
  · simp only [eval,add_zero,l _ (mem_range.mp hi),r _ (mem_range.mp hj),Scan.realize]
    have hs : (0:ℝ) < s := by exact_mod_cast q
    field_simp
  simp [eval]

def every (_ _ : ℕ) := true

theorem rect (m n : ℕ) (x y : ℕ → ℝ) (F : Scan.Kernel) :
    weighted m n x y F every = ∑ i ∈ range m, x i*Scan.contract n y (F i) := by
  simp only [weighted,every,ite_true,Scan.contract,mul_sum,mul_assoc]

end Polar
end
end HP3D.Profile.Compact
