module

public import HP3D.DepthLevels

/-! The holes in a run occupy the two terminal columns, so the counts at the first two heights and the total number of holes are exact. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Block
variable {k : ℕ} (b : Block k)

theorem absent (j : ℕ) :
    (∑ i ∈ range b.n, if j < b.toChoice.low i then 1 else 0) = min 2 (b.e-2*j) := by
  have := b.ok.wide
  have a (i : ℕ) : (if j < b.toChoice.low i then 1 else 0) =
      (if i=b.n-2 then (if j < (b.e+1)/2 then 1 else 0) else 0) +
      (if i=b.n-1 then (if j < b.e/2 then 1 else 0) else 0) := by
    unfold Choice.low
    split_ifs <;> omega
  simp_rw [a]
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left (mem_range.mpr (by omega)),
    ite_eq_left (mem_range.mpr (by omega))]
  split_ifs <;> omega

theorem below {j : ℕ} (e : j < k-1) :
    Posts.layer b.posts j + min 2 (b.e-2*j) = b.n := by
  rw [← b.absent]
  exact b.missing e

theorem total :
    (∑ j ∈ range (k-1), (b.n-Posts.layer b.posts j)) = b.e := by
  have t (j : ℕ) (e : j ∈ range (k-1)) :
      b.n-Posts.layer b.posts j=∑ i ∈ range b.n, if j < b.toChoice.low i then 1 else 0 := by
    have := b.missing (mem_range.mp e)
    omega
  rw [sum_congr rfl t,sum_comm,← b.ok.count_low]
  refine sum_congr rfl fun i _ => ?_
  have := b.ok.shallow i
  rw [sum_boole,show {j ∈ range (k-1) | j < b.toChoice.low i}=range (b.toChoice.low i) by
    ext j; simp; omega,card_range,Nat.cast_id]

end Block

namespace Posts
variable {k : ℕ} {l : List Post}

theorem ordered (e : 3 ≤ k) (h : Valid k l) : layer l 0 ≤ layer l 1 := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    have := (h _ List.mem_cons_self).2.1
    specialize ih h.tail
    simp only [layer,List.countP_cons,Post.has,decide_eq_true_eq] at ih ⊢
    split_ifs <;> omega

noncomputable def densityCount (l : List Post) (i : ℕ) := (layer l i:ℝ)

theorem add (l r : List Post) :
    densityCount (l++r) = fun i => densityCount l i+densityCount r i := by
  funext i
  simp [densityCount,layer]

end Posts

end HP3D.Profile.Runs.Depth
