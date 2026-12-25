module

public import HP3D.CompactPatternAverages
public import HP3D.CompactRowDot

/-! Exact integer numerators for the Pattern.average and bonus of a normalized scan pattern. -/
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
abbrev Raw := ℕ → ℕ → ℤ

def coeffs (b : Raw) : Pattern.Offers := fun i j => (b i.val j:ℝ)/1000000000000

def inner (a b : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => inner a b n + a n * b n

def magnitude (iso : Bool) (r i : ℕ) :=
  inner (entry r) (mapEntry iso i) 15

def pay (iso : Bool) (b : Raw) (r s : ℕ) :=
  inner (magnitude iso s) (b r) (routes iso)

theorem inner_eval {n : ℕ} {a b : ℕ → ℤ} {x y : ℕ → ℝ} {X Y : ℝ}
    (h : ∀ i < n, (a i:ℝ) = X*x i) (v : ∀ i < n, (b i:ℝ) = Y*y i) :
    (inner a b n:ℝ) = X*Y*contract n x y := by
  induction n with
  | zero => simp [inner,contract]
  | succ n ih =>
    rw [inner,Int.cast_add,Int.cast_mul,ih (fun i l => h i (by omega))
      (fun i l => v i (by omega)),h n (by omega),v n (by omega),contract,contract,sum_range_succ]
    ring

theorem entry_real (i : Fin 67) (a : ℕ) :
    (entry i.val a:ℝ) = Scan.count i * pattern i a := by
  rw [pattern,mul_div_cancel₀ _ (count_pos i).ne']

theorem mag_real (iso : Bool) (i : Fin 67) (a : ℕ) :
    (magnitude iso i.val a:ℝ) = Scan.count i * 2 * Pattern.average (mapping iso) (pattern i) a := by
  apply inner_eval (fun j _ => entry_real i j)
  intro j _
  simp only [mapping]
  ring

theorem pay_real (iso : Bool) (b : Raw) (r s : Fin 67) :
    (pay iso b r.val s.val:ℝ) = Scan.count s * 2 * 1000000000000 *
      contract (routes iso) (Pattern.average (mapping iso) (pattern s)) (coeffs b r) := by
  apply inner_eval (fun j _ => mag_real iso s j)
  intro j _
  simp only [coeffs]
  ring

end Rate
end
end HP3D.Profile.Compact
