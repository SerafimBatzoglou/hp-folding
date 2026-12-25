module

public import HP3D.CompactRowLinear

/-! Evaluate arbitrary sparse rows, packed graph bounds, and nonnegative slack combinations. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace AuditRow
open HP3D.Wide
variable {k n : ℕ} {z : ℕ → ℝ}

def sum (w : ℕ → Block) : Dual.Form → Block
  | [] => blank
  | (a,i)::r => (scale a (w i)).plus (sum w r)

def sparse (k n : ℕ) := sum (variableAt k n)

def vector (k n i : ℕ) : Vector.Matrix → Block
  | [] => blank
  | (l,f)::r =>
    if f i = 0 then vector k n i r
    else (scale (f i) (variableAt k n l)).plus (vector k n i r)

theorem sum_valid {w : ℕ → Block} {t : ℕ → ℝ} (h : ∀ i, Valid k n z (w i) (t i))
    (r : Dual.Form) : Valid k n z (sum w r) (Dual.amount t r) := by
  induction r with
  | nil => exact zero
  | cons e r ih =>
    obtain ⟨a,i⟩ := e
    exact ((h i).mul a).add ih

theorem sparse_valid (r : Dual.Form) :
    Valid k n z (sparse k n r) (Dual.amount z r) :=
  sum_valid single r

theorem vector_valid (i : ℕ) (d : Vector.Matrix) :
    Valid k n z (vector k n i d) (Vector.amount z i d) := by
  induction d with
  | nil => exact zero
  | cons e r ih =>
    obtain ⟨l,f⟩ := e
    rw [vector,Vector.amount]
    split
    · rename_i h
      simpa only [h,Int.cast_zero,zero_mul,zero_add] using ih
    exact ((single l).mul (f i)).add ih

/-- Packs an arbitrary nonnegative combination of the verified slack forms. -/
def mixture (k n : ℕ) (q : ℕ → Dual.Form) :=
  sum (fun i => sparse k n (q i))

theorem mixture_valid (q : ℕ → Dual.Form) (l : Dual.Form) :
    Valid k n z (mixture k n q l) (Dual.amount (fun i => Dual.amount z (q i)) l) :=
  sum_valid (fun _ => sparse_valid _) l

def positive (l : Dual.Form) := l.all fun e => decide (0 ≤ e.1)

theorem combination {l : Dual.Form} {q : ℕ → ℝ}
    (pos : ∀ i, 0 ≤ q i) (h : positive l) : 0 ≤ Dual.amount q l := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih =>
    obtain ⟨a,i⟩ := e
    simp only [positive,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [Dual.amount]
    exact add_nonneg (mul_nonneg (by exact_mod_cast h.1) (pos i)) (ih h.2)
end AuditRow
end
end HP3D.Profile.Compact
