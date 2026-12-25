module

public import HP3D.CompactPolarSlice

/-! A kernel-computable test for a zero homogeneous cubic, including signed input vectors. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Polar
open HP3D.Wide AuditRow
open Dual (amount)
def empty (k : ℕ) (b : Block) := decide (b.bound < bias k) && decide (b.data = 0)

theorem empty_ok {k n : ℕ} {z : ℕ → ℝ} {b : Block} {v : ℝ}
    (ok : Valid k n z b v) (h : empty k b) : v = 0 := by
  simp only [empty,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨f,t,rfl⟩ := ok h.1
  have u := t.result (by simp [Block.check,h.1,h.2,passes])
  have w := (t.times (-1)).result (by simp [Block.check,Block.times,h.1,h.2,passes])
  apply sum_eq_zero
  intro i hi
  have l := u i (mem_range.mp hi)
  have r := w i (mem_range.mp hi)
  simp [show f i = 0 by omega]

def check (k n : ℕ) (d : List ℕ) (ts : List Term) (i : ℕ) :=
  d.all fun j => empty k (row k n j (slice i ts))

theorem valid {k n : ℕ} {d : List ℕ} {ts : List Term}
    (u : fits d ts) (p : ∀ i ∈ d, check k n d ts i = true) (z : ℕ → ℝ) : eval z ts = 0 := by
  have r : 6*eval z ts = 0 := by
    rw [← six u]
    apply sum_eq_zero
    intro i hi
    rw [← row_sum]
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro j hj
    have s := List.all_eq_true.mp (p i (List.mem_toFinset.mp hi)) j (List.mem_toFinset.mp hj)
    rw [empty_ok (row_valid j (slice i ts)) s,mul_zero]
  linarith only [r]

end Polar
end
end HP3D.Profile.Compact
