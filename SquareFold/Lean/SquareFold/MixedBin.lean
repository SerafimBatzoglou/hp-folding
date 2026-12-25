module

public import SquareFold.MixedRoute
public import SquareFold.ThinFold
public import SquareFold.SlotSites

/-! After a cut just before a bin label, the bin's free centers
follow every retained reference. Include singletons in this claim. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP SquareFold.Units Alignment Swing
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {u x y : ℤ}

theorem token_before (d : Disjoint A B) (h : u ∈ armB rev B)
    (p : x ∈ oneBin rev A B u) (m : y ∈ tokens rev B) :
    roll (Sites.period w) (u-1) y < roll (Sites.period w) (u-1) x := by
  have i : x ∈ X rev (partX rev A B u) := Finset.image_mono _ Finset.inter_subset_right p
  rcases Finset.mem_union.mp m with j|j
  · exact before_bin d h i j
  have g := (single_mem j).1
  have k : y-1 ∈ X rev B := first_site m
  have hx := (free_sub (one_sub p)).2
  have sx := Arc.sep_coord d hx (label_site h)
  have sy := Arc.sep_coord d hx k
  have room := same_room hx k
  have ny : -1-x ∉ heads (Y rev B) := by
    intro e
    have a : x ∈ X rev B := by simpa using reflected.mp (head_mem e)
    exact (Arc.sep_coord d hx a).1 rfl
  obtain ⟨v,a,rfl⟩ := Finset.mem_image.mp i
  obtain ⟨_,c⟩ := Finset.mem_filter.mp a
  unfold ownerX at c
  have ord : -1-u = -y ∨ Arc.between (-1-u) (-1-coord rev v) (-y) :=
    or_iff_not_imp_left.mpr (Arc.next_order (reflected.mp h) g (by omega) ny)
  unfold Arc.between at ord
  unfold roll
  split_ifs <;> omega

theorem clear_lap (s : Sides A B) (d : Disjoint A B)
    (p : x ∈ Swing.free rev A B) (q : y ∈ tokens rev B) (i j : ℕ) :
    let P := Sites.period w
    let z := x+P*(i:ℤ)
    let t := y+P*(j:ℤ)
    z+4 ≤ t ∨ t + margin (decide (y ∈ singles rev B)) ≤ z := by
  have c := cross s (free_sub p).1 q
  have := free_gap s d p q
  have hp := (Sites.board rev A).pos
  change 0 < Sites.period w at hp
  have step {a b : ℕ} (l : a < b) :
      Sites.period w*(a:ℤ) + Sites.period w ≤ Sites.period w*(b:ℤ) := by
    simpa only [Nat.cast_add,Nat.cast_one,mul_add,mul_one] using
      Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (show a+1 ≤ b by omega)) hp.le
  simp only [margin,decide_eq_true_eq]
  rcases lt_trichotomy i j with h|rfl|h
  · have := step h
    omega
  · omega
  have := step h
  split <;> omega

end SquareFold.Mixed
