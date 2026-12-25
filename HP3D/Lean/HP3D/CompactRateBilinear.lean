module

public import HP3D.CompactRateNumerator
public import HP3D.CompactRowMatrix

/-! Exact bilinear calculations with normalized scan patterns and a sparse matrix of flow forms. -/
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
def bilinear (k n : ℕ) (H : Rows) (i j : ℕ) : ℕ → Block
  | 0 => blank
  | m+1 =>
    let v := bilinear k n H i j m
    if entry i m = 0 then v else
      v.plus (AuditRow.scale (entry i m) (AuditRow.dot k n (H m) (entry j) 15))

theorem vector_valid {k n s : ℕ} (u : 0 < s) (H : Rows) (z : ℕ → ℝ) (i : ℕ) (j : Fin 67) :
    AuditRow.Valid k n z (AuditRow.dot k n (H i) (entry j.val) 15)
      ((s*1000000000000:ℝ)*Scan.count j*contract 15 (pattern j) (realize s H z i)) := by
  have swap (f g : ℕ → ℝ) : contract 15 f g = contract 15 g f :=
    sum_congr rfl fun a _ => mul_comm _ _
  rw [swap]
  refine dot_valid ?_ (fun a _ => entry_real j a)
  intro a _
  unfold realize
  have hs : (0:ℝ) < s := by exact_mod_cast u
  field_simp

theorem partial_valid {k n s : ℕ} (u : 0 < s) (H : Rows) (z : ℕ → ℝ) (i j : Fin 67) (m : ℕ) :
    AuditRow.Valid k n z (bilinear k n H i.val j.val m)
      ((s*1000000000000:ℝ)*Scan.count i*Scan.count j*
        (∑ a ∈ range m, pattern i a*contract 15 (pattern j) (realize s H z a))) := by
  induction m with
  | zero =>
    rw [sum_range_zero,mul_zero]
    exact AuditRow.zero
  | succ m ih =>
    rw [bilinear,sum_range_succ]
    split
    · rename_i h
      have t : pattern i m = 0 := by simp [pattern,h]
      rwa [t,zero_mul,add_zero]
    have w := ih.add ((vector_valid (k:=k) (n:=n) u H z m j).mul (entry i.val m))
    rw [entry_real] at w
    convert w using 1
    ring

theorem bilinear_valid {k n s : ℕ} (u : 0 < s) (H : Rows) (z : ℕ → ℝ) (i j : Fin 67) :
    AuditRow.Valid k n z (bilinear k n H i.val j.val 15)
      ((s*1000000000000:ℝ)*Scan.count i*Scan.count j*
        cross 15 (realize s H z) (pattern i) (pattern j)) := partial_valid u H z i j 15

end Rate
end
end HP3D.Profile.Compact
