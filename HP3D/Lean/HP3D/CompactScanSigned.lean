module

public import HP3D.CompactScanVertex

/-! Split signs on individual patterns before using the 21 by 21 matrix of prices. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Scan

def axis (k : ℕ) := if k < 15 then k else k-6
def polarity (k : ℕ) : ℝ := if k < 15 then 1 else -1

def positive (i : Fin 66) (k : ℕ) :=
  if k < 9 then vertex i k else max (polarity k*vertex i (axis k)) 0

theorem positive_nn (i : Fin 66) (k : ℕ) : 0 ≤ positive i k := by
  have e : ∀ j : Fin 67, ∀ l : Fin 9, 0 ≤ entry j.val l.val := by decide +kernel
  unfold positive
  split
  · rename_i lt
    apply div_nonneg _ (count_pos _).le
    exact_mod_cast e (skip i) ⟨k,lt⟩
  exact le_max_right _ _

theorem eval_signed (i : Fin 66) (f : ℕ → ℝ) :
    ∑ k ∈ range 21, positive i k*(polarity k*f (axis k)) =
      ∑ k ∈ range 15, vertex i k*f k := by
  rw [sum_range_add (n:=15) (m:=6),sum_range_add (n:=9) (m:=6),
      sum_range_add (f:=fun k => vertex i k*f k) (n:=9) (m:=6),add_assoc,← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro k hk
    have a := mem_range.mp hk
    have b : k < 15 := by omega
    simp [positive,polarity,axis,a,b]
  apply sum_congr rfl
  intro k hk
  have a := mem_range.mp hk
  have b : 9+k < 15 := by omega
  have c : ¬ 9+k < 9 := by omega
  have d : ¬ 15+k < 9 := by omega
  have e : ¬ 15+k < 15 := by omega
  have g : 15+k-6 = 9+k := by omega
  simp only [positive,axis,polarity,b,c,d,e,g,ite_true,ite_false,one_mul,neg_one_mul]
  rcases le_total 0 (vertex i (9+k)) with t|t
  · rw [max_eq_left t,max_eq_right (neg_nonpos.mpr t)]
    ring
  rw [max_eq_right t,max_eq_left (neg_nonneg.mpr t)]
  ring

def cross (n : ℕ) (H : ℕ → ℕ → ℝ) (a b : ℕ → ℝ) :=
  ∑ i ∈ range n, a i * ∑ j ∈ range n, b j * H i j

def signedMatrix (H : ℕ → ℕ → ℝ) (k l : ℕ) :=
  polarity k*(polarity l*H (axis k) (axis l))

theorem cross_signed (i j : Fin 66) (H : ℕ → ℕ → ℝ) :
    cross 21 (signedMatrix H) (positive i) (positive j) =
      cross 15 H (vertex i) (vertex j) := by
  unfold cross
  rw [← eval_signed i (fun k => ∑ l ∈ range 15, vertex j l*H k l)]
  apply sum_congr rfl
  intro k _
  apply congrArg (positive i k * ·)
  rw [← eval_signed j (H (axis k)),mul_sum]
  apply sum_congr rfl
  intro l _
  unfold signedMatrix
  ring

end Scan

end
end HP3D.Profile.Compact
