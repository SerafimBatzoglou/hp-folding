module

public import HP3D.CompactRateNumeric

/-! Linear combinations of checked packed flow forms at a common scale. -/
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
abbrev Cells := ℕ → ℕ → Block

def traceSum (B : ℕ → Block) (f : ℕ → ℤ) : ℕ → Block
  | 0 => blank
  | m+1 => (traceSum B f m).plus (AuditRow.scale (f m) (B m))

variable {k n : ℕ} {z : ℕ → ℝ} {M N : ℝ}

theorem trace_valid {B : ℕ → Block} {f : ℕ → ℤ} {x y : ℕ → ℝ}
    (h : ∀ i, AuditRow.Valid k n z (B i) (M*x i)) (e : ∀ i, (f i:ℝ) = N*y i) (m : ℕ) :
    AuditRow.Valid k n z (traceSum B f m) (M*N*contract m x y) := by
  induction m with
  | zero => simp only [traceSum,contract,range_zero,sum_empty,mul_zero]; exact AuditRow.zero
  | succ m ih =>
    have u := ih.add ((h m).mul (f m))
    rw [e] at u
    rw [traceSum,contract,sum_range_succ,mul_add]
    rw [show M*N*(x m*y m) = N*y m*(M*x m) by ring]
    exact u

def Scaled (k n : ℕ) (z : ℕ → ℝ) (M : ℝ) (B : Cells) (x : Kernel) :=
  ∀ i j, AuditRow.Valid k n z (B i j) (M*x i j)

def expand (k n a : ℕ) (D : Rows) : Cells :=
  fun i j => AuditRow.scale (a:ℤ) (sparse k n (D i j))

theorem expand_ok (k n : ℕ) (z : ℕ → ℝ) {a s m : ℕ} (D : Rows)
    (p : 0 < s) (h : a*s=m) :
    Scaled k n z (m*1000000000000) (expand k n a D) (realize s D z) := by
  intro i j
  subst m
  unfold expand
  have v := (sparse_valid (k:=k) (n:=n) (z:=z) (D i j)).mul (a:ℤ)
  rw [Int.cast_natCast] at v
  convert v using 1
  unfold realize
  push_cast
  have : (0:ℝ) < s := by exact_mod_cast p
  field_simp

def replaceCols (B L : Cells) : Cells := fun i j =>
  if j = 3 ∨ j = 4 then (L i j).plus (AuditRow.scale 10 (B i 10)) else L i j

theorem replaceCols_ok {B L : Cells} {d l : Kernel} (x : Scaled k n z M B d)
    (y : Scaled k n z M L l) :
    Scaled k n z M (replaceCols B L) (restored d l) := by
  intro i j
  unfold replaceCols restored
  split
  · have t := (y i j).add ((x i 10).mul 10)
    convert t using 1
    push_cast
    ring
  rw [add_zero]
  exact y i j

end Rate
end
end HP3D.Profile.Compact
