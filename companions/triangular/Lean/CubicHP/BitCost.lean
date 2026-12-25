module

public import CubicHP.AmplifyConstants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

/-! Bit discrepancies and uniform finite averages. -/
@[expose] public section
namespace CubicHP.LongCode

open Mix
abbrev Bit := ZMod 2
abbrev Word (X : Type) := X → Bit
abbrev Proof (X : Type) := Word X → Bit

def cost (u v : Bit) : ℚ := if u = v then 0 else 1
@[simp] theorem self (u : Bit) : cost u u = 0 := ite_eq_left rfl

theorem cost_nn (u v : Bit) : 0 ≤ cost u v := by unfold cost; split <;> norm_num
theorem cost_symm (u v : Bit) : cost u v = cost v u := by simp [cost,eq_comm]
theorem exact_bit {u v : Bit} (h : cost u v < 1) : u = v := by
  by_contra n
  simp [cost,n] at h

theorem triangle (u v w : Bit) : cost u w ≤ cost u v + cost v w := by
  by_cases e : u = v
  · simp [e]
  · rw [cost, cost,ite_eq_right e]
    split <;> linarith [cost_nn v w]

theorem combine (op : Bit → Bit → Bit) (a b x y : Bit) :
    cost (op a b) (op x y) ≤ cost a x + cost b y := by
  have bound (s t : Bit) : cost s t ≤ 1 := by unfold cost; split <;> norm_num
  by_cases e : a = x
  · by_cases g : b = y
    · simp [e,g]
    · rw [show cost b y = 1 from ite_eq_right g]
      linarith [bound (op a b) (op x y),cost_nn a x]
  · rw [show cost a x = 1 from ite_eq_right e]
    linarith [bound (op a b) (op x y),cost_nn b y]

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem avg_add (f g : X → ℚ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  simp only [mean,Finset.sum_add_distrib,add_div]

theorem avg_mul (a : ℚ) (f : X → ℚ) :
    mean (fun x => a*f x) = a * mean f := by
  simp only [mean,← Finset.mul_sum,mul_div_assoc]

theorem avg_flip (f : X → Y → ℚ) :
    mean (fun x => mean (f x)) = mean (fun y => mean (fun x => f x y)) := by
  simp only [mean,div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_comm,mul_right_comm]

theorem min_avg [Nonempty X] (f : X → ℚ) : ∃ x, f x ≤ mean f := by
  obtain ⟨x,_,h⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨x,(mean_const (V := X) (f x)).symm.trans_le (mean_mono (fun i => h i (Finset.mem_univ i)))⟩

theorem avg_le [Nonempty X] {f : X → ℚ} {c : ℚ} (e : ∀ i, f i ≤ c) : mean f ≤ c :=
  (mean_mono (g := fun _ => c) e).trans_eq (mean_const _)

theorem le_avg [Nonempty X] {f : X → ℚ} {c : ℚ} (e : ∀ i, c ≤ f i) : c ≤ mean f :=
  (mean_const (V := X) c).symm.trans_le (mean_mono e)

end CubicHP.LongCode
