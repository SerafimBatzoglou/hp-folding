module

public import SquareFold.TrianglePair
public import SquareFold.ArcAccept

/-! Combine the two physical bounds for 16 matches with the marked
singleton and tilted charges for the same reading. -/
@[expose] public section

namespace SquareFold.Units
open Middle Large

theorem triangle_accept (s t : Finset ℤ) (dis : Disjoint (heads s) (reflect (-1) (heads t))) {xs ys : List ℕ} {W q x y k B H M E F : ℤ} :
    let p := matrix s t
    let l := p.A+p.n
    let r := p.B+p.m
    let a := E+q+r-x
    let b := y+k
    let d := min (x-p.g) (x-(q-l+1)/2)
    let h := retained W x y H q l
    let c0 := sixCap W a (F+q+l) x k q l (bisected W a (F+q+l) x k (balanced W a (F+q+l) x k M))
    let c := if W ≤ 32 ∧ y = 22 ∧ b = 22 ∧ 39 ≤ a then min c0 12 else c0
    q = (marks s t).card → y = (pairs t).card → x = (pairs s).card →
    k = 2*(count t:ℤ)-t.card →
    Parts xs h → Parts ys c →
    E ≤ (xs.sum:ℤ) → F ≤ (ys.sum:ℤ) →
    2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) + max 0 (a+b-(a-x)*k) ≤ B →
    (ys.length:ℤ) ≤ xs.length+l+r →
    (xs.length:ℤ) ≤ ys.length+b-(F+1)/2 →
    returns W q x y k B H M l r E F = false →
    (W ≤ 32 → y = 22 → 40 ≤ a → Parts xs (8+d)) →
    (W ≤ 32 → ((y = 21 ∧ 39 ≤ a) ∨ (y = 22 ∧ 38 ≤ a)) → Parts xs (9+d)) →
    (W ≤ 32 → y = 20 → 40 ≤ a → Parts xs (11+d)) →
    (W ≤ 32 → y = 19 → 41 ≤ a → Parts xs (12+d)) →
    (W ≤ 32 → ((y = 22 ∧ b = 22 ∧ 39 ≤ a ∧ c ≤ 12) ∨
      (y = 21 ∧ b = 23 ∧ 39 ≤ a ∧ c ≤ 14) ∨ (y = 20 ∧ b = 24 ∧ 41 ≤ a ∧ c ≤ 14)) →
      PairLimit ys (if y = 22 then 20 else 24)) →
    (xs.length = 2 → W ≤ 2*y → E ≤ d+Swing.allowance W y) →
    (W ≤ 32 → xs.length = 3 →
      (20 ≤ y → E ≤ d+25) ∧ (21 ≤ y → E ≤ d+24)) →
    (W ≤ 2*y → PairLimit xs (d+Swing.allowance W y)) →
    2*((q-x)*r-q)+a+b-(a-x)*k + 2*(runPairs xs ys:ℤ) - 2*xs.length*(ys.length:ℤ) ≤ B →
    p.credit + Bonus.supplement s t + 2*(runPairs xs ys:ℤ) -
      min (xs.length:ℤ) (q-p.g)*(ys.length:ℤ) + (Bonus.saved s t).card ≤ B →
    triangleCut W q x y k B H M l r E F = false := by
  intro p l r a b d h c0 c eq num nx sing px py e f ordinary gap rev old aa ab ac ad cols two three pairs rounded improved
  have x' : Parts xs (triangleCap W a h y d) := by
    unfold triangleCap
    split
    · rename_i ok
      exact ⟨px.pos,fun i m => le_min (px.cap i m) ((aa ok.1 ok.2.1 ok.2.2).cap i m)⟩
    split
    · rename_i ok
      exact ⟨px.pos,fun i m => le_min (px.cap i m) ((ab ok.1 ok.2).cap i m)⟩
    split
    · rename_i ok
      exact ⟨px.pos,fun i m => le_min (px.cap i m) ((ac ok.1 ok.2.1 ok.2.2).cap i m)⟩
    split
    · rename_i ok
      exact ⟨px.pos,fun i m => le_min (px.cap i m) ((ad ok.1 ok.2.1 ok.2.2).cap i m)⟩
    exact px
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
  have first : triangleFirst W q x y k B H M l r E F = false := by
    unfold triangleFirst
    apply Bool.eq_false_iff.mpr
    intro bad
    rcases Bool.or_eq_true_iff.mp bad with small|test
    · obtain ⟨big,lt⟩ := of_decide_eq_true small
      exact lt.not_ge (Bonus.solo_price s t eq nx big).1
    obtain ⟨large,tests⟩ := Bool.and_eq_true_iff.mp test
    let v := x-(q-l+1)/2
    have dv : d ≤ v := min_le_right _ _
    have hv : Parts xs (triangleCap W a h y v) := by
      apply x'.raising
      unfold triangleCap
      split_ifs <;> omega
    have pl : PairLimit xs (v+Swing.allowance W y) :=
      (pairs (of_decide_eq_true large)).imp (fun z => le_trans z (add_le_add_left dv _))
    have relaxed : G + 2*(runPairs xs ys:ℤ) - min (xs.length:ℤ) q*(ys.length:ℤ) ≤ B :=
      le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
        (min_le_min le_rfl (sub_le_self q lo)) (by omega : 0 ≤ (ys.length:ℤ))) _) posted
    have p2 : xs.length = 2 → W ≤ 2*y → E ≤ v+Swing.allowance W y :=
      fun p l => (two p l).trans (add_le_add_left dv _)
    have p3 : W ≤ 32 → xs.length = 3 →
        (20 ≤ y → E ≤ v+25) ∧ (21 ≤ y → E ≤ v+24) :=
      fun h k => ⟨fun z => ((three h k).1 z).trans (add_le_add_left dv _),
        fun z => ((three h k).2 z).trans (add_le_add_left dv _)⟩
    let good := fun {C : ℤ} => hv.triangle_pair_accept (C := C) py e f ordinary relaxed
      p2 p3 rounded pl gap rev cols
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
  unfold triangleCut
  refine Bool.or_eq_false_iff.mpr ⟨Bool.or_eq_false_iff.mpr ⟨first,old⟩,?_⟩
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨large,all⟩ := Bool.and_eq_true_iff.mp bad
  have limit := pairs (of_decide_eq_true large)
  let safe := fun {C : ℤ} => x'.triangle_pair_accept (C := C) py e f ordinary posted two three rounded limit gap rev cols
  rcases Bool.or_eq_true_iff.mp (Middle.between all lo hi) with fail|fail
  · exact Bool.noConfusion ((safe fst).symm.trans fail)
  rcases Bool.or_eq_true_iff.mp fail with direct|fail
  · have a := (px.raising (le_max_left h c)).lower (py.raising (le_max_right h c))
    have b : (xs.length:ℤ)*ys.length ≤ runPairs xs ys := by rw [← Nat.cast_mul]; omega
    have d := mul_le_mul_of_nonneg_right (min_le_left (xs.length:ℤ) (q-p.g))
      (show 0 ≤ (ys.length:ℤ) by omega)
    have upper : G ≤ B := by omega
    exact (of_decide_eq_true direct).not_ge (bill.trans upper)
  exact Bool.noConfusion ((safe (mul_le_mul_of_nonneg_left bill (by decide : (0:ℤ) ≤ 8))).symm.trans fail)

end SquareFold.Units
