module

public import SquareFold.PairedRuns
public import SquareFold.PairedTest

/-! No consistent charge on the same two run lists can pass the
rejection test. Both lists come from the same reading. -/
@[expose] public section
namespace SquareFold.Large
open Middle
variable {xs ys : List ℕ} {H M E F B q y l r G X k : ℤ}

theorem pairedZ_le (x : Parts xs H) (t : Parts ys M) (ord : H ≤ M)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ)) :
    pairedZ E F H M ≤ (runPairs xs ys:ℤ) := by
  have z : min E F ≤ (runPairs xs ys:ℤ) := by have := runs_min xs ys; omega
  unfold pairedZ
  dsimp only
  split
  · rename_i a
    have := unequal x t ord e (by omega : M+min H (F-M) ≤ _) (min_le_left _ _) a.2 a.1
    omega
  split
  · rename_i a
    have := x.full_rows (a.trans f)
    omega
  exact z

theorem paired_accept (x : Parts xs H) (t : Parts ys M) (ord : H ≤ M) (pos : 1 ≤ M)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ))
    (ordinary : 2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) ≤ B)
    (posted : G + 2*(runPairs xs ys:ℤ) - xs.length*(ys.length:ℤ) ≤ B)
    (charge : splitCost q X y k l r ≤ 8*G) : pairedReject q X y k B H M l r E F = false := by
  simp only [pairedReject,decide_eq_false_iff_not]
  rintro (bad|⟨big,room,bad⟩)
  · have := pairedZ_le x t ord e f
    linarith only [this,bad,ordinary,posted,charge]
  have u : Parts xs M := ⟨x.pos,fun a m => (x.cap a m).trans ord⟩
  have := u.paired t pos e f big ordinary room
  omega

end SquareFold.Large
namespace SquareFold.Units
open SquareHP Middle Large Cuts
variable {w : Word} {s t : Finset (Idx w)} {m v W : ℤ}

theorem ordinary_bill {r : Bool} (d : Disjoint s t) (h : runPrice r s t v false) :
    2*(runPairs (lengthsX r s t) (lengthsY r s t):ℤ) +
      2*(lengthsX r s t).length*((lengthsY r s t).length:ℤ) ≤ K s t v := by
  have a := price_bound _ _ _ d (cut_le _ _ _ false h)
  change (∑ _ ∈ grid r s t, (0:ℤ)) + _ + 2*_ * _ ≤ _ at a
  rw [Finset.sum_const_zero,zero_add] at a
  exact a

def singleCount (s t : Finset (Idx w)) :=
  most s t + s.card - (edges s t).card - (isolated s t).card

theorem exposed_single (s t : Finset (Idx w)) (r : Bool) :
    ((exposedTips (X r s) (X r t)).card:ℤ) ≤ singleCount s t := by
  have n := Finset.card_le_card (exposed_once (X r s) (X r t))
  rw [one_direction] at n
  have y : population s t r ≤ most s t := by
    cases r
    · exact le_max_left _ _
    exact le_max_right _ _
  have a := (degree_one r s t).1
  simp only [matrix,Y] at a
  unfold singleCount
  unfold population Y at y
  omega

theorem flags_single (sides : Alignment.Sides s t) (d : Disjoint s t) (low : v < W)
    (a : ∀ h : units t < units s, Prior.Paid d h (fun _ => Prior.rule d h) v)
    (lt : (units t:ℤ) < units s) {R : ℤ} (bound : 2*highCost s t ≤ R) :
    pairedFlags s.card t.card (2*W-1) (units t) (units s) (most s t) R
      (singleCount s t) = false := by
  have h : units t < units s := by omega
  let i := Prior.countFlags d h false
  let j := Prior.countFlags d h true
  have lo : 0 ≤ min i j := le_min (Prior.count_nonneg d h _) (Prior.count_nonneg d h _)
  have ord : min i j ≤ max i j := (min_le_left _ _).trans (le_max_left _ _)
  have hi : max i j ≤ singleCount s t :=
    max_le ((Prior.flag_tips sides d h false).trans (exposed_single _ _ _))
      ((Prior.flag_tips sides d h true).trans (exposed_single _ _ _))
  have lim : max i j ≤ flagCap R := by
    apply tight_cap
    by_cases sm : max i j ≤ 2
    · exact Or.inl sm
    right
    unfold highCost at bound
    rcases le_total i j with e|e
    · rw [max_eq_right e]
      have z : j*(j-2) ≤ cost s t true := Prior.tight_cost sides d h true (by omega)
      omega
    rw [max_eq_left e]
    have z : i*(i-2) ≤ cost s t false := Prior.tight_cost sides d h false (by omega)
    omega
  have cost : 2*(Middle.v t.card (2*W-1) (units t) (units s)-8*most s t-
      2*((s.card:ℤ)-units s)) + expense (s.card-units s) (t.card-units t)
      (2*(units t:ℤ)-t.card) (max i j) (min i j) ≤ 0 := by
    have z := (Prior.counts d h sides).directed (a h)
    have mono := mul_le_mul_of_nonneg_right (show 2*v+1 ≤ 2*W-1 by omega)
      (show 0 ≤ (units s:ℤ) by omega)
    dsimp only [directedCost,Middle.v,i,j] at z ⊢
    linarith only [z,mono,total_most s t]
  apply Bool.eq_false_iff.mpr
  intro pass
  unfold pairedFlags at pass
  have u := of_decide_eq_true (Middle.between pass (lo.trans ord) (le_min hi lim))
  have := extremes lo ord u.1 u.2
  omega

end SquareFold.Units
