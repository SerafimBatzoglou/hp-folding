module

public import SquareFold.TightTurnPair
public import SquareFold.ArcAccept

/-! Combine the physical group bounds at the odd target with the marked
singleton and tilted charges for the same reading. -/
@[expose] public section

namespace SquareFold.Units
open Middle Large

theorem twice_cap {xs : List ℕ} {h : ℤ} (p : Parts xs h) : PairLimit xs (2*h) := by
  rw [PairLimit,List.pairwise_iff_getElem]
  intro i j hi hj _
  have := p.cap _ (List.getElem_mem hi)
  have := p.cap _ (List.getElem_mem hj)
  omega

theorem tight_accept (s t : Finset ℤ) (dis : Disjoint (heads s) (reflect (-1) (heads t))) {xs ys : List ℕ} {W q x y k B H M E F : ℤ} :
    let p := matrix s t
    let l := p.A+p.n
    let r := p.B+p.m
    let a := E+q+r-x
    let b := y+k
    let d := min (x-p.g) (x-(q-l+1)/2)
    let h := retained W x y H q l
    let c0 := sixCap W a (F+q+l) x k q l (bisected W a (F+q+l) x k (balanced W a (F+q+l) x k M))
    let c := if W ≤ 25 ∧ y = 17 ∧ 31 ≤ a then min c0 (8+k) else c0
    q = (marks s t).card → y = (pairs t).card → x = (pairs s).card →
    k = 2*(count t:ℤ)-t.card →
    Parts xs h → Parts ys c →
    E ≤ (xs.sum:ℤ) → F ≤ (ys.sum:ℤ) →
    2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) + max 0 (a+b-(a-x)*k) ≤ B →
    (ys.length:ℤ) ≤ xs.length+l+r →
    (xs.length:ℤ) ≤ ys.length+b-(F+1)/2 →
    returns W q x y k B H M l r E F = false →
    Parts xs (tightTurnCap W a h y d) →
    (∀ c', Parts ys c' → Parts.colHigh W a y c' → PairLimit ys (2*Parts.colJ a y+b-y)) →
    (W ≤ 25 → xs.length = 3 →
      (y = 15 → 32 ≤ a → E ≤ d+20) ∧ (y = 16 → 31 ≤ a → E ≤ d+17)) →
    (W ≤ 2*y → PairLimit xs (d+tightTurnPair W a y)) →
    (W ≤ 25 → y = 16 → 32 ≤ a → Parts xs (4+d) ∨ Parts ys (8+k)) →
    2*((q-x)*r-q)+a+b-(a-x)*k + 2*(runPairs xs ys:ℤ) - 2*xs.length*(ys.length:ℤ) ≤ B →
    p.credit + Bonus.supplement s t + 2*(runPairs xs ys:ℤ) -
      min (xs.length:ℤ) (q-p.g)*(ys.length:ℤ) + (Bonus.saved s t).card ≤ B →
    tightTurnCut W q x y k B H M l r E F = false := by
  intro p l r a b d h c0 c eq num nx sing px py e f ordinary gap rev old x' cols three pairs joint rounded improved
  have ky : y ≤ b := by have := cover t; unfold b; omega
  have limit {v : ℤ} (dv : d ≤ v) (hv : Parts xs (tightTurnCap W a h y v)) :
      PairLimit xs (if W ≤ 2*y then v+tightTurnPair W a y else 2*tightTurnCap W a h y v) := by
    split
    · rename_i good
      exact (pairs good).imp (fun z => le_trans z (add_le_add_left dv _))
    exact twice_cap hv
  obtain ⟨lo,hi,bill⟩ := Bonus.arc_price s t dis eq num nx sing
  let G := p.credit + Bonus.supplement s t + (Bonus.saved s t).card
  have posted : G + 2*(runPairs xs ys:ℤ) - min (xs.length:ℤ) (q-p.g)*(ys.length:ℤ) ≤ B := by
    unfold G
    omega

  have fst : fastPrice q x y k l r ≤ 8*G := by
    have fast : fastPrice q x y k l r ≤ 8*(p.credit + Bonus.supplement s t) :=
      Bonus.fast_price s t eq num nx sing
    unfold G
    omega
  have first : tightTurnFirst W q x y k B H M l r E F = false := by
    unfold tightTurnFirst
    apply Bool.eq_false_iff.mpr
    intro bad
    rcases Bool.or_eq_true_iff.mp bad with small|tests
    · obtain ⟨big,lt⟩ := of_decide_eq_true small
      exact lt.not_ge (Bonus.solo_price s t eq nx big).1
    let v := x-(q-l+1)/2
    have dv : d ≤ v := min_le_right _ _
    have hv : Parts xs (tightTurnCap W a h y v) := by
      apply x'.raising
      unfold tightTurnCap
      split_ifs <;> omega
    have pl := limit dv hv
    have relaxed : G + 2*(runPairs xs ys:ℤ) - min (xs.length:ℤ) q*(ys.length:ℤ) ≤ B :=
      le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
        (min_le_min le_rfl (sub_le_self q lo)) (by omega : 0 ≤ (ys.length:ℤ))) _) posted
    have p3 : W ≤ 25 → xs.length = 3 →
        (y = 15 → 32 ≤ a → E ≤ v+20) ∧ (y = 16 → 31 ≤ a → E ≤ v+17) :=
      fun h k => ⟨fun i j => ((three h k).1 i j).trans (add_le_add_left dv _),
        fun i j => ((three h k).2 i j).trans (add_le_add_left dv _)⟩
    let good := fun {C : ℤ} => hv.tight_pair_accept (C := C) py e f ordinary relaxed
      p3 rounded pl gap rev ky (cols _ py)
    rcases Bool.or_eq_true_iff.mp tests with cheap|top
    · obtain ⟨big,fail⟩ := Bool.and_eq_true_iff.mp cheap
      have sq := of_decide_eq_true big
      have sb : soloFloor q x l r ≤ 8*G := by
        have z : soloFloor q x l r ≤ 8*(p.credit + Bonus.supplement s t) :=
          (Bonus.solo_price s t eq nx sq).2
        unfold G
        omega
      have pay : (if q+2 ≤ y then max (soloFloor q x l r) (splitCost q x y k l r)
          else soloFloor q x l r) ≤ 8*G := by
        split
        · rename_i many
          have z : splitCost q x y k l r ≤ 8*(p.credit + Bonus.supplement s t) :=
            Bonus.split_price s t eq num nx sing sq many
          apply max_le sb
          unfold G
          omega
        exact sb
      exact Bool.noConfusion ((good pay).symm.trans fail)
    exact Bool.noConfusion ((good fst).symm.trans top)
  unfold tightTurnCut
  refine Bool.or_eq_false_iff.mpr ⟨Bool.or_eq_false_iff.mpr ⟨first,old⟩,?_⟩
  apply Bool.eq_false_iff.mpr
  intro bad
  have pl := limit le_rfl x'
  let safe := fun {C : ℤ} => x'.tight_pair_accept (C := C) py e f ordinary posted three rounded pl gap rev ky (cols _ py)
  rcases Bool.or_eq_true_iff.mp (Middle.between bad lo hi) with fail|fail
  · exact Bool.noConfusion ((safe fst).symm.trans fail)
  rcases Bool.or_eq_true_iff.mp fail with earlier|test
  · rcases Bool.or_eq_true_iff.mp earlier with direct|fail
    · have a := (px.raising (le_max_left h c)).lower (py.raising (le_max_right h c))
      have b : (xs.length:ℤ)*ys.length ≤ runPairs xs ys := by rw [← Nat.cast_mul]; omega
      have d := mul_le_mul_of_nonneg_right (min_le_left (xs.length:ℤ) (q-p.g))
        (show 0 ≤ (ys.length:ℤ) by omega)
      have upper : G ≤ B := by omega
      exact (of_decide_eq_true direct).not_ge (bill.trans upper)
    exact Bool.noConfusion ((safe (mul_le_mul_of_nonneg_left bill (by decide : (0:ℤ) ≤ 8))).symm.trans fail)
  obtain ⟨i,right⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨ok,left⟩ := Bool.and_eq_true_iff.mp i
  obtain ⟨small,n,big⟩ := of_decide_eq_true ok
  have price := mul_le_mul_of_nonneg_left bill (by decide : (0:ℤ) ≤ 8)
  rcases joint small n big with h0|c1
  · have x0 : Parts xs (min (tightTurnCap W a h y d) (4+d)) :=
      ⟨x'.pos,fun i m => le_min (x'.cap i m) (h0.cap i m)⟩
    have pass := x0.tight_pair_accept py e f ordinary posted three rounded pl gap rev ky (cols _ py) price
    exact Bool.noConfusion (pass.symm.trans left)
  have y0 : Parts ys (min c (8+k)) := ⟨py.pos,fun i m => le_min (py.cap i m) (c1.cap i m)⟩
  have pass := x'.tight_pair_accept y0 e f ordinary posted three rounded pl gap rev ky (cols _ y0) price
  exact Bool.noConfusion (pass.symm.trans right)

end SquareFold.Units
