module

public import SquareFold.SiteTransfer

/-! The successor in the inward Y order is the clockwise predecessor
in common coordinates. This remains true for a moved opening. -/
@[expose] public section
namespace SquareFold.Cuts
variable {A B : Finset ℤ} {x y z k : ℤ}

def offset (A B : Finset ℤ) (y z : ℤ) := pos A B (rank A B y) z

theorem offset_eq (hy : y ∈ A ∪ B) (hz : z ∈ A ∪ B) (h : k ∈ cuts A B) :
    offset A B y z = pos A B k z - pos A B k y +
      (if pos A B k z < pos A B k y then size A B else 0) := by
  have := rank_bounds hy
  have := rank_bounds hz
  have := Finset.mem_Ico.mp h
  unfold offset pos
  split_ifs <;> omega

def NextY (A B : Finset ℤ) (x y : ℤ) : Prop :=
  x ∈ B ∧ y ∈ B ∧ x ≠ y ∧
    ∀ z ∈ B, z ≠ y → offset A B y x ≤ offset A B y z

theorem NextY.unique {v : ℤ} (a : NextY A B x y) (b : NextY A B v y) : x = v :=
  pos_inj (Finset.mem_union_right _ a.1) (Finset.mem_union_right _ b.1)
    (c := rank A B y) (le_antisymm (a.2.2.2 v b.1 b.2.2.1) (b.2.2.2 x a.1 a.2.2.1))

theorem inner_next (a : x ∈ B) (b : y ∈ B) (h : k ∈ cuts A B)
    (lt : pos A B k y < pos A B k x)
    (skip : ∀ z ∈ B, pos A B k y < pos A B k z → pos A B k z < pos A B k x → False) :
    NextY A B x y := by
  have u := Finset.mem_union_right A a
  have v := Finset.mem_union_right A b
  refine ⟨a,b,fun e => lt.ne (congrArg _ e.symm),fun z mem ne => ?_⟩
  have w := Finset.mem_union_right A mem
  have := pos_bound h u
  have := pos_bound h w
  have : pos A B k z ≤ pos A B k y ∨ pos A B k x ≤ pos A B k z := by
    by_contra! g
    exact skip z mem g.1 g.2
  have : pos A B k z ≠ pos A B k y := fun e => ne (pos_inj w v e)
  rw [offset_eq v u h,offset_eq v w h]
  split_ifs <;> omega

theorem wrap_next (a : x ∈ B) (b : y ∈ B) (h : k ∈ cuts A B)
    (eq : pos A B k x = 0) (posY : 0 < pos A B k y)
    (top : ∀ z ∈ B, pos A B k z ≤ pos A B k y) : NextY A B x y := by
  have u := Finset.mem_union_right A a
  have v := Finset.mem_union_right A b
  refine ⟨a,b,fun e => by rw [e] at eq; omega,fun z mem ne => ?_⟩
  have w := Finset.mem_union_right A mem
  have := top z mem
  have := pos_bound h w
  have : pos A B k z ≠ pos A B k y := fun e => ne (pos_inj w v e)
  rw [offset_eq v u h,offset_eq v w h]
  split_ifs <;> omega

end SquareFold.Cuts

namespace SquareFold.Sites
open SquareFold.Units
variable {s t : Finset ℤ} {n k h : ℤ} {P : ℤ → Prop} {p q : ℤ × ℤ}

theorem Adjacent.nextY (a : Adjacent s t k p q) (f : Frame s t n P) :
    Cuts.NextY (heads s) (reflect (-1) (heads t)) p.2 q.2 := by
  apply Cuts.inner_next a.prev.hb a.curr.hb (a.prev.fits f).valid
    (neg_lt_neg_iff.mp ((a.prev.nested a.curr f).mp a.lt))
  intro z hz l r
  apply a.gapY f (-1-z) (reflected.mp hz)
  · rw [← ry_eq,desc,show -1-(-1-z)=z by omega]
    exact neg_lt_neg r
  rw [← ry_eq,desc,show -1-(-1-z)=z by omega]
  exact neg_lt_neg l

theorem Transfer.nextY (a : Transfer s t k h p) (f : Frame s t n P)
    (j : Belongs s t h q) (e : Earliest s t h q) :
    Cuts.NextY (heads s) (reflect (-1) (heads t)) p.2 q.2 := by
  have lo := Finset.card_pos.mpr ⟨_,j.hb⟩
  apply Cuts.wrap_next a.src.hb j.hb (j.fits f).valid a.first
    (lt_of_lt_of_le (by omega) (j.fits f).right.1)
  intro z hz
  apply le_of_not_gt
  intro too
  have b : desc s t h (-1-z) < ry s t h q := by
    rw [desc,show -1-(-1-z)=z by omega]
    exact neg_lt_neg too
  obtain ⟨x,m⟩ := j.beforeY f (reflected.mp hz) b
  rw [show -1-(-1-z)=z by omega] at m
  exact ((m.nested j f).mpr (neg_lt_neg too)).not_ge (e _ m)

end SquareFold.Sites
