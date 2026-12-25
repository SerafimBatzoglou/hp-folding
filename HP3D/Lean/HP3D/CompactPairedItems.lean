module

public import HP3D.CompactPairedData

/-! A uniform inequality for each retained slot product of the paired cubic. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Paired

open Credits

inductive Tag where
  | single
  | mass
  | blank

def Tag.cols (j : ℕ) : Tag → List ℕ
  | .single => []
  | .mass => [j+25]
  | .blank => [j+41]

def Tag.factor (a b : ℝ) : Tag → ℝ
  | .single => 1
  | .mass => a
  | .blank => b

structure Item where
  w : ℕ
  k : ℕ
  l : ℕ
  hi : Bool
  tag : Tag

def Item.row (i j : ℕ) (r : Item) : Row :=
  sorted (r.w, (i+r.k)::(j+r.l)::(if r.hi then i+121 else i+120)::
    (if r.hi then j+123 else j+122)::r.tag.cols j)

def Item.pay (z : ℕ → ℝ) (i j : ℕ) (a b L H : ℝ) (r : Item) :=
  (r.w:ℝ)/8 * z (i+r.k) * z (j+r.l) *
    ((if r.hi then H else L) * r.tag.factor a b)

variable {z : ℕ → ℝ} {i j : ℕ} {a b L H : ℝ}

theorem Item.actual (r : Item) (z : ℕ → ℝ) (i j : ℕ) :
    term z (r.row i j) / 8 =
      r.pay z i j (z (j+25)) (z (j+41))
        (z (i+120)*z (j+122)) (z (i+121)*z (j+123)) := by
  rw [row,sorted_term]
  obtain ⟨w,k,l,u,t⟩ := r
  cases u <;> cases t <;> simp [term,pay,Tag.cols,Tag.factor] <;> ring

theorem Item.lower (r : Item) (p : ∀ k, 0 ≤ z k)
    (an : 0 ≤ a) (bn : 0 ≤ b) (av : a ≤ z (j+25)) (bv : b ≤ z (j+41))
    (lv : L ≤ z (i+120)*z (j+122)) (hv : H ≤ z (i+121)*z (j+123)) :
    r.pay z i j a b L H ≤ term z (r.row i j)/8 := by
  rw [r.actual]
  have x : 0 ≤ r.tag.factor a b := by
    cases r.tag <;> first | exact zero_le_one | exact an | exact bn
  have y : r.tag.factor a b ≤ r.tag.factor (z (j+25)) (z (j+41)) := by
    cases r.tag <;> first | exact av | exact bv | exact le_rfl
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg r.w) (by norm_num)) (p _)) (p _))
  split
  · exact mul_le_mul hv y x (mul_nonneg (p _) (p _))
  exact mul_le_mul lv y x (mul_nonneg (p _) (p _))

def payment (z : ℕ → ℝ) (i j : ℕ) (a b L H : ℝ) (items : List Item) :=
  (items.map (Item.pay z i j a b L H)).sum

theorem payment_lower (items : List Item) (p : ∀ k, 0 ≤ z k)
    (an : 0 ≤ a) (bn : 0 ≤ b) (av : a ≤ z (j+25)) (bv : b ≤ z (j+41))
    (lv : L ≤ z (i+120)*z (j+122)) (hv : H ≤ z (i+121)*z (j+123)) :
    payment z i j a b L H items ≤ sum z (items.map (Item.row i j))/8 := by
  induction items with
  | nil => simp [payment,sum]
  | cons r tail ih =>
    simp only [payment,sum,List.map_cons,List.sum_cons,add_div] at ih ⊢
    exact add_le_add (r.lower p an bn av bv lv hv) ih

end Paired

end
end HP3D.Profile.Compact
