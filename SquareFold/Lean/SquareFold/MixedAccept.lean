module

public import SquareFold.MixedPair
public import SquareFold.TightTurnAccept

/-! A low-scoring reading survives the mixed test at
the actual number of marked pairs. -/
@[expose] public section
namespace SquareFold.Units
open Middle Large

theorem mixed_accept (s t : Finset ℤ) (dis : Disjoint (heads s) (reflect (-1) (heads t))) {xs ys : List ℕ} {W q x y k B H M E F : ℤ} :
    let p := matrix s t
    let l := p.A+p.n
    let r := p.B+p.m
    let a := E+q+r-x
    let b := y+k
    let d := min (x-p.g) (x-(q-l+1)/2)
    let h := retained W x y H q l
    let c := sixCap W a (F+q+l) x k q l (bisected W a (F+q+l) x k (balanced W a (F+q+l) x k M))
    q = (marks s t).card → y = (pairs t).card → x = (pairs s).card →
    k = 2*(count t:ℤ)-t.card →
    Parts xs h → Parts ys c →
    E ≤ (xs.sum:ℤ) → F ≤ (ys.sum:ℤ) →
    2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) + max 0 (a+b-(a-x)*k) ≤ B →
    (ys.length:ℤ) ≤ xs.length+l+r →
    (xs.length:ℤ) ≤ ys.length+b-(F+1)/2 →
    returns W q x y k B H M l r E F = false →
    (W ≤ 23 → ((excess (shareX a y h) xs).sum:ℤ) ≤ d) →
    (W ≤ 23 → ((excess (shareY a y c) ys).sum:ℤ) ≤ k) →
    (W ≤ 23 → ∀ T, PairLimit xs T → PairLimit xs (firstTwo a b y d T)) →
    (W ≤ 23 → yEx a b y F ys.length = false) →
    (W ≤ 2*y → PairLimit xs (d+Swing.allowance W y)) →
    2*((q-x)*r-q)+a+b-(a-x)*k + 2*(runPairs xs ys:ℤ) - 2*xs.length*(ys.length:ℤ) ≤ B →
    p.credit + Bonus.supplement s t + 2*(runPairs xs ys:ℤ) -
      min (xs.length:ℤ) (q-p.g)*(ys.length:ℤ) + (Bonus.saved s t).card ≤ B →
    mixCut W q x y k B H M l r E F = false := by
  intro p l r a b d h c eq num nx sing px py e f ordinary gap rev old left right mixed opposite pairs rounded improved
  unfold mixCut
  refine Bool.or_eq_false_iff.mpr ⟨old,?_⟩
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨small,scan⟩ := Bool.and_eq_true_iff.mp bad
  have xl := left (of_decide_eq_true small)
  have yl := right (of_decide_eq_true small)
  have limit : PairLimit xs (if W ≤ 2*y then d+Swing.allowance W y else 2*h) := by
    split
    · exact pairs ‹_›
    exact twice_cap px
  have strengthened := mixed (of_decide_eq_true small) _ limit
  have other := opposite (of_decide_eq_true small)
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
  let safe := fun {C : ℤ} => (px.cap_excess xl).mixed_accept (C := C)
    (py.cap_excess yl) e f ordinary posted rounded strengthened gap rev
    (shareX_pos a y h) (shareY_pos a y c) xl yl other
  rcases Bool.or_eq_true_iff.mp (Middle.between scan lo hi) with fail|fail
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
