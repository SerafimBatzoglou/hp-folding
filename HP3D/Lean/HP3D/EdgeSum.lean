module

public import HP3D.EdgeIndex

/-! Sum the capacities on both vertical and diagonal directions
and on the three opposite neighbors without duplication. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Way
namespace Fund

variable (D W : Finset Ix)

def money (e : Ix × Ix) :=
  if e.1 ∈ D ∧ e.2 ∈ D then capacity W e.1 e.2 else 0

def share (i : Ix) :=
  2*(money D W (i,nextZ i) + money D W (i,diag i)) +
    (money D W (i,peer flat i) + money D W (i,peer tilt i) + money D W (i,peer high i))

theorem money_swap (e : Ix × Ix) : money D W e.swap = money D W e := by
  simp only [money,Prod.fst_swap,Prod.snd_swap,and_comm,symmetric W e.2 e.1]

theorem money_nonneg (e : Ix × Ix) : 0 ≤ money D W e := by
  unfold money; split
  · exact nonneg ..
  exact le_rfl

theorem share_nonneg (i : Ix) : 0 ≤ share D W i := by
  unfold share
  have := money_nonneg D W
  exact add_nonneg (mul_nonneg (by norm_num) (add_nonneg (this _) (this _)))
    (add_nonneg (add_nonneg (this _) (this _)) (this _))

theorem sum_le (E : Links) : (∑ e ∈ E, money D W e) ≤ total D W := by
  have g : (∑ e ∈ E, money D W e) = ∑ e ∈ E ∩ (D ×ˢ D), money D W e := by
    symm
    apply sum_subset inter_subset_left
    intro e u v
    rw [money,ite_eq_right (fun z => v (mem_inter.mpr ⟨u,mem_product.mpr z⟩))]
  rw [g]
  apply le_trans (sum_le_sum_of_subset_of_nonneg (t:=D ×ˢ D) inter_subset_right
    (fun _ _ _ => money_nonneg D W _))
  rw [sum_product]
  exact le_of_eq (sum_congr rfl fun i h => sum_congr rfl fun j t =>
    ite_eq_left (show i ∈ D ∧ j ∈ D from ⟨h,t⟩))

theorem arrow_sum (E : Finset Ix) (f : Ix → Ix) :
    (∑ e ∈ arrows E f, money D W e) = ∑ i ∈ E, money D W (i,f i) :=
  sum_image (fun _ _ _ _ h => congrArg Prod.fst h)

theorem share_sum (s : Slide) : (∑ i ∈ inside s, share D W i) ≤ total D W := by
  have g := sum_le D W (chosen (inside s))
  rw [chosen,sum_union (disjoint s),sum_union (no_repeats s),
    sum_image Prod.swap_injective.injOn] at g
  simp only [money_swap] at g
  simp only [forward,across,sum_union (level_sep s),
    sum_union (face_sep s (show flat ≠ tilt by decide)),
    sum_union (disjoint_union_left.mpr ⟨face_sep s (show flat ≠ high by decide),
      face_sep s (show tilt ≠ high by decide)⟩),arrow_sum] at g
  simp only [share,sum_add_distrib,two_mul]
  exact g

end Fund

namespace Release
variable {s : Slide} {a : Gaps} {r : ℕ}

theorem neighbor_score (h : r+s.len ≤ a.length) :
    let b := Profile.segment a r s.len
    7*(s.len:ℝ) + 2*positives b + (∑ i ∈ s.grid, rebate h i) +
      (∑ i ∈ Fund.inside s, Fund.share (losses h) (saves h) i) ≤
      2*value 6 b + (∑ i ∈ s.grid, s.pay a r i) + 36*s.w + 54*s.N :=
  le_trans (add_le_add_right (Fund.share_sum _ _ _) _) (combined h)

end Release
end
end HP3D.Lower.Patch
