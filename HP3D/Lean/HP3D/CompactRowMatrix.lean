module

public import HP3D.CompactRowTransfer
public import HP3D.CompactScanPrice

/-! Compare both orientations of every signed entry with the actual graph inequalities. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Scan
open HP3D.Wide AuditRow

abbrev Rows := ℕ → ℕ → Dual.Form

def realize (s : ℕ) (d : Rows) (z : ℕ → ℝ) : Kernel :=
  fun i j => Dual.amount z (d i j) / ((s:ℝ)*1000000000000)

def orientation (k : ℕ) : ℤ := if k < 15 then 1 else -1

theorem cast_orientation (k : ℕ) : (orientation k:ℝ) = polarity k := by
  unfold orientation polarity
  split <;> norm_num

def margin (k n s : ℕ) (H : Rows) (G : Grid) (i j : ℕ) : Block :=
  let l := sparse k n (H (axis i) (axis j))
  let r := sparse k n (H (axis j) (axis i))
  (AuditRow.scale (orientation i*orientation j) (l.plus r)).minus
    (AuditRow.scale (2*s*G i j) (variableAt k n 0))

theorem margin_valid (k n s : ℕ) (H : Rows) (G : Grid) (i j : ℕ)
    {z : ℕ → ℝ} (a : z 0 = 1) (pos : 0 < s) :
    AuditRow.Valid k n z (margin k n s H G i j)
      ((2*s*1000000000000:ℝ)*(signedMatrix (sym (realize s H z)) i j -
        unitPrice 1000000000000 G i j)) := by
  have v := (((sparse_valid (n:=n) (k:=k) (z:=z) (H (axis i) (axis j))).add
      (sparse_valid (H (axis j) (axis i)))).mul (orientation i*orientation j)).sub
      ((single 0).mul (2*s*G i j))
  apply (show ∀ {b : Block} {x y : ℝ}, AuditRow.Valid k n z b x → x = y → AuditRow.Valid k n z b y from by
    intro b x y p e; exact e ▸ p) v
  rw [Int.cast_mul,cast_orientation,cast_orientation,a]
  unfold signedMatrix sym realize unitPrice
  push_cast
  have h : (0:ℝ) < s := by exact_mod_cast pos
  field_simp

def matrixTest (k n s : ℕ) (H : Rows) (G : Grid) (d : Vector.Matrix) (q : ℕ → Dual.Form)
    (u : ℕ → ℕ → Ticket) :=
  ∀ i j : Fin 21, test k n 231 d q (u i.val j.val) (margin k n s H G i.val j.val) = true

theorem verified_matrix {k n s : ℕ} {H : Rows} {G : Grid} {d : Vector.Matrix}
    {q : ℕ → Dual.Form} {u : ℕ → ℕ → Ticket}
    (h : matrixTest k n s H G d q u) (pos : 0 < s)
    {z : ℕ → ℝ} (t : AuditRow.Ready z 231 d q) (i : ℕ) (l : i < 21)
    (j : ℕ) (m : j < 21) :
    unitPrice 1000000000000 G i j ≤ signedMatrix (sym (realize s H z)) i j := by
  have a := AuditRow.transfer t (margin_valid k n s H G i j t.mass pos) (h ⟨i,l⟩ ⟨j,m⟩)
  have w : 0 < (2*s*1000000000000:ℝ) := by positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right a w)

end Scan
end
end HP3D.Profile.Compact
