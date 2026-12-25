module

public import SquareFold.ArcPairBound
public import SquareFold.SingleAccept

/-! The singleton and tilted lower bounds hold for the same counts,
so take their maximum before minimizing over the counts. -/
@[expose] public section
namespace SquareFold.Units.Bonus
open Middle

theorem arc_price (s t : Finset ℤ) (dis : Disjoint (heads s) (reflect (-1) (heads t))) {q x y k : ℤ}
    (eq : q = (marks s t).card) (num : y = (pairs t).card)
    (nx : x = (pairs s).card) (sing : k = 2*(count t:ℤ)-t.card) :
    let p := matrix s t
    0 ≤ p.g ∧ p.g ≤ min x (min (q-(p.A+p.n)) (q/2)) ∧
    arcTrial q x y k (p.A+p.n) (p.B+p.m) p.g ≤ p.credit+supplement s t +
      (saved s t).card := by
  subst q
  intro p
  let q : ℤ := (marks s t).card
  let l := p.A+p.n
  let r := p.B+p.m
  let u : ℤ := (longD s t).card
  have a : p.n ≤ u := Int.ofNat_le.mpr (Finset.card_le_card (longBoth_sub s t))
  have b : u ≤ x := by rw [nx]; exact Int.ofNat_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
  have f : p.f ≤ x := by
    rw [nx]
    exact Int.ofNat_le.mpr (Finset.card_le_card (show both s t ⊆ pairs s from
      fun _ h => (Finset.mem_filter.mp h).2.1))
  have g : p.g ≤ x := by rw [nx]; exact Int.ofNat_le.mpr (both_matching s t)
  have c : p.f ≤ q-r := both_opposite s t
  have d : p.g ≤ q-l := by
    have bound := both_opposite t s
    rw [marks_symm t s] at bound
    exact bound
  have nf : p.n ≤ p.f := Int.ofNat_le.mpr (long_le _ _)
  have mg : p.m ≤ p.g := Int.ofNat_le.mpr (long_le _ _)
  have sx : 2*p.f+p.c+p.i+p.A = q := p.sizeX
  have sy : 2*p.g+p.d+p.j+p.B = q := p.sizeY
  have := p.ha
  have := p.hb
  have := p.hi
  have := p.hj
  have := p.hc
  have := p.hd
  unfold l r q at *
  have up : u ≤ x-((marks s t).card:ℤ)+p.f+(p.A+p.n) := by
    rw [nx]
    exact long_capacity s t
  refine ⟨p.hg,by omega,?_⟩
  unfold arcTrial
  dsimp only
  refine le_trans (leastTo_le (j := p.n) p.hn (by omega)) ?_
  refine le_trans (leastOver_le (j := p.f) (by omega) (by omega)) ?_
  refine le_trans (leastOver_le (j := p.m) (by have := p.hm; omega) (by omega)) ?_
  split
  · omega
  rw [add_right_comm p.credit]
  apply add_le_add (max_le (le_add_of_le_of_nonneg (max_le p.dual_bill p.tilted_bill) (by omega)) ?_)
  · refine le_trans (leastOver_le (j := u) a (by omega)) ?_
    exact corner_extra s t rfl num nx sing
  refine (p.single_bill x).trans (add_le_add le_rfl ?_)
  rw [nx]
  exact saved_count dis

end SquareFold.Units.Bonus

namespace SquareFold.Units
open Middle Large

theorem arc_accept (s t : Finset ℤ) (dis : Disjoint (heads s) (reflect (-1) (heads t))) {xs ys : List ℕ} {W q x y k B H M E F : ℤ} :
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
    (W ≤ 27 → y = 18 → 33 ≤ a → Parts xs (9+d)) →
    (W ≤ 27 → y = 17 → 34 ≤ a → Parts xs (11+d)) →
    (W ≤ 27 → y = 18 → b = 19 → 34 ≤ a → c ≤ 11 → PairLimit ys 19) →
    (xs.length = 2 → W ≤ 2*y → E ≤ d+Swing.allowance W y) →
    (W ≤ 26 → 17 ≤ y → xs.length = 3 → E ≤ d+21) →
    (W ≤ 2*y → PairLimit xs (d+Swing.allowance W y)) →
    2*((q-x)*r-q)+a+b-(a-x)*k + 2*(runPairs xs ys:ℤ) - 2*xs.length*(ys.length:ℤ) ≤ B →
    p.credit + Bonus.supplement s t + 2*(runPairs xs ys:ℤ) -
      min (xs.length:ℤ) (q-p.g)*(ys.length:ℤ) + (Bonus.saved s t).card ≤ B →
    arcCut W q x y k B H M l r E F = false := by
  intro p l r a b d h c eq num nx sing px py e f ordinary gap rev old eighteen seventeen cols two three pairs rounded improved
  unfold arcCut
  refine Bool.or_eq_false_iff.mpr ⟨old,?_⟩
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨large,all⟩ := Bool.and_eq_true_iff.mp bad
  have limit := pairs (of_decide_eq_true large)
  have x' : Parts xs (arcCap W a h y d) := by
    unfold arcCap
    split
    · rename_i ok
      exact ⟨px.pos,fun i m => le_min (px.cap i m) ((eighteen ok.1 ok.2.1 ok.2.2).cap i m)⟩
    split
    · rename_i ok
      exact ⟨px.pos,fun i m => le_min (px.cap i m) ((seventeen ok.1 ok.2.1 ok.2.2).cap i m)⟩
    exact px
  obtain ⟨lo,hi,bill⟩ := Bonus.arc_price s t dis eq num nx sing
  let G := p.credit + Bonus.supplement s t + (Bonus.saved s t).card
  have posted : G + 2*(runPairs xs ys:ℤ) - min (xs.length:ℤ) (q-p.g)*(ys.length:ℤ) ≤ B := by
    unfold G
    omega
  let safe := fun {C : ℤ} => x'.stops_accept (C := C) py e f ordinary posted two three rounded limit gap rev cols
  rcases Bool.or_eq_true_iff.mp (Middle.between all lo hi) with fail|fail
  · have fst : fastPrice q x y k l r ≤ 8*G := by
      have fast : fastPrice q x y k l r ≤ 8*(p.credit + Bonus.supplement s t) :=
        Bonus.fast_price s t eq num nx sing
      unfold G
      omega
    exact Bool.noConfusion ((safe fst).symm.trans fail)
  rcases Bool.or_eq_true_iff.mp fail with direct|fail
  · have a := (px.raising (le_max_left h c)).lower (py.raising (le_max_right h c))
    have b : (xs.length:ℤ)*ys.length ≤ runPairs xs ys := by rw [← Nat.cast_mul]; omega
    have d := mul_le_mul_of_nonneg_right (min_le_left (xs.length:ℤ) (q-p.g))
      (show 0 ≤ (ys.length:ℤ) by omega)
    have upper : G ≤ B := by omega
    exact (of_decide_eq_true direct).not_ge (bill.trans upper)
  exact Bool.noConfusion ((safe (mul_le_mul_of_nonneg_left bill (by decide : (0:ℤ) ≤ 8))).symm.trans fail)

end SquareFold.Units
