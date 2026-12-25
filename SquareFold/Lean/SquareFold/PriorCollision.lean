module

public import SquareFold.PriorProducts

/-! Two distinct plain centers flanking a single inserted Y can
spend one bond. Coincident centers cannot. The flanking case uses
a different first site of a forward X double for each such pair. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment SquareFold.Units

def clash (S : Finset ℤ) (x y : ℤ) : ℤ :=
  if x+y=2 ∧ x-2 ∈ pairs S then 1 else 0

def extraCost (S : Finset ℤ) (a b : Cell ℤ ℤ) := clash S a.slot.center b.slot.center

theorem extra_nonneg (S : Finset ℤ) (a b : Cell ℤ ℤ) : 0 ≤ extraCost S a b := by
  unfold extraCost clash
  split <;> decide

theorem clash_bound (S T : Finset ℤ) :
    ∑ x ∈ tips S, ∑ y ∈ tips T, clash S x y ≤ ((pairs S).card:ℤ) := by
  have e (x : ℤ) : ∑ y ∈ tips T, clash S x y ≤ if x-2 ∈ pairs S then (1:ℤ) else 0 := by
    by_cases p : x-2 ∈ pairs S
    · simp only [clash,p,and_true,↓reduceIte,show ∀ y : ℤ, x+y=2 ↔ y=2-x by intro; omega]
      simp
      split <;> decide
    simp [clash,p]
  apply (Finset.sum_le_sum fun x _ => e x).trans
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  apply Int.ofNat_le.mpr
  apply Finset.card_le_card_of_injOn (· - 2)
  · exact fun _ h => (Finset.mem_filter.mp h).2
  intro x _ y _ z
  exact sub_left_injective z

variable {w : Word} {A B : Finset (Idx w)} {d : Disjoint A B} {h : units B < units A}

theorem extra_sum (d : Disjoint A B) (h : units B < units A) :
    cross (reading d h false).cells (reading d h true).cells (extraCost (X false A)) ≤
      (A.card:ℤ)-units A := by
  have e := cross_perm (center_perm (reading d h false)) (center_perm (reading d h true))
    (clash (X false A))
  rw [← cross_map,tip_order,tip_order] at e
  apply le_trans e.le
  obtain ⟨a,b,_,_⟩ := inventories (apart_tips d false)
  obtain ⟨c,f,_,_⟩ := inventories (apart_tips d true)
  simp only [cross,tally,← List.sum_toFinset _ a,← List.sum_toFinset _ c,b,f]
  apply (clash_bound _ _).trans
  have t := pair_count (X false A)
  rw [X_card,X_count] at t
  omega

theorem cell_x {rev : Bool} {a : Cell ℤ ℤ} (i : a ∈ (reading d h rev).cells) :
    a.slot.center ∈ tips (X rev A) := by
  have z := cell_center (d := chosen_disjoint d rev) (h := chosen_more h rev) (rev := rev) i
  rwa [chosen_fix,chosen_coords] at z

theorem collision {x y : ℤ} {a b : Option (Ending ℤ)}
    (i : Cell.plain x a ∈ (reading d h false).cells)
    (j : Cell.plain y b ∈ (reading d h true).cells)
    (z : x+y=2) : clash (X false A) x y = 1 := by
  have l : x ∈ tips (X false A) := cell_x i
  have r : y ∈ tips (X true A) := cell_x j
  have b := signed_flip (rev := true) (Finset.mem_sdiff.mp r).1
  have m : x-2 ∈ pairs (X false A) := by
    apply (criterion _ _).mpr
    rw [sub_add_cancel]
    exact ⟨by rwa [show x-2= -y by omega],Finset.mem_sdiff.mp l⟩
  simp [clash,z,m]

theorem unequal {rev : Bool} {x y : ℤ} {a : Option (Ending ℤ)} {p : Ending ℤ}
    (s : Sides A B) (i : Cell.plain x (some p) ∈ (reading d h rev).cells)
    (j : Cell.plain y a ∈ (reading d h (!rev)).cells) (f : p.run.flag) :
    x = p.tip+1 ∧ x+y ≠ 0 := by
  have t := prior_neighbor (d := chosen_disjoint d rev) (h := chosen_more h rev) (rev := rev) i f
  refine ⟨t,fun e => ?_⟩
  have u := prior_flag (d := chosen_disjoint d rev) (h := chosen_more h rev) (rev := rev) i f
  apply plain_empty (d := chosen_disjoint d (!rev)) (h := chosen_more h (!rev))
    (rev := !rev) (chosen_sides s _) j
  rw [show y+1= -p.tip by omega]
  exact signed_flip (Finset.mem_sdiff.mp u.1).1

end SquareFold.Prior
