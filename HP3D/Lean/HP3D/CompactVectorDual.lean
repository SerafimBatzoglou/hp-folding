module

public import HP3D.CompactVector

/-! One arc test checks every lane of a matrix of potentials, without trusting the supplied bit patterns. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Vector
open HP3D.Wide

abbrev Matrix := List (ℕ × Tensor.Form)

def amount (z : ℕ → ℝ) (i : ℕ) : Matrix → ℝ
  | [] => 0
  | (l,f)::xs => (f i : ℝ)*z l + amount z i xs

def cost (j : ArcId) (i : ℕ) : Matrix → ℤ
  | [] => 0
  | (l,f)::xs => (if bit l j then f i else 0) + cost j i xs

def code (k n : ℕ) (j : ArcId) : Matrix → Block
  | [] => ⟨0,0⟩
  | (l,f)::xs =>
    if bit l j then (Tensor.stack k 1 f n).plus (code k n j xs) else code k n j xs

theorem represents (k n : ℕ) (j : ArcId) (m : Matrix) :
    Represents k n (code k n j m) (fun i => cost j i m) := by
  induction m with
  | nil => exact Represents.zero k n
  | cons t xs ih =>
    obtain ⟨l,f⟩ := t
    simp only [code,cost]
    split
    · exact (Tensor.stacked k 1 f n).first.plus ih
    simpa only [zero_add] using ih

theorem mean (p : ArcId → ℝ) (m : Matrix) (i : ℕ) :
    amount (col p) i m = ∑ j, p j * cost j i m := by
  induction m with
  | nil => simp [amount,cost]
  | cons t xs ih =>
    obtain ⟨l,f⟩ := t
    rw [amount,ih,col,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [cost]
    cases bit l j <;> simp
    ring

abbrev Witness := ℕ → ℕ

def arcTest (k n : ℕ) (m : Matrix) (w : Witness) (j : ArcId) :=
  let a := potential k n (w (src j).val)
  let b := potential k n (w (dst j).val)
  (((code k n j m).plus a).minus b).check k n

def check (k n : ℕ) (m : Matrix) (w : Witness) :=
  (List.range 2621).all fun t => if h : t < 2621 then arcTest k n m w ⟨t,h⟩ else false

theorem sound {k n : ℕ} {m : Matrix} {w : Witness} (a : check k n m w)
    {p : ArcId → ℝ} (h : Flow p) {i : ℕ} (hi : i < n) :
    0 ≤ amount (col p) i m := by
  rw [mean,← h.balance (fun u => (entry k n (w u.val) i:ℝ))]
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (h.nonneg j)
  have t : arcTest k n m w j := by
    obtain ⟨l,d⟩ := j
    have q := List.all_eq_true.mp a l (List.mem_range.mpr d)
    rw [dite_eq_left d] at q
    exact q
  have b := (((represents k n j m).plus (valid k n (w (src j).val))).minus
    (valid k n (w (dst j).val))).result t i hi
  have c : entry k n (w (dst j).val) i - entry k n (w (src j).val) i ≤ cost j i m :=
    by linarith only [b]
  exact_mod_cast c

end Vector

end
end HP3D.Profile.Compact
