module

public import SquareFold.ReturnAccept
public import SquareFold.LinkPrice
public import SquareFold.EvenMarked
public import SquareFold.LinkRanks
public import SquareFold.Triple

/-! Check the new rejection test against both actual lists.
For the nested test, choose a single largest X part. -/
@[expose] public section
namespace SquareFold.Large.Parts
open Middle
variable {xs ys : List ℕ} {R T S W X Y b δ h c E F l r B C G : ℤ}

theorem peak_accept (x : Parts xs h) (y : Parts ys c)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ))
    (ordinary : 2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) + δ ≤ B)
    (posted : G + 2*(runPairs xs ys:ℤ) - min (xs.length:ℤ) S*(ys.length:ℤ) ≤ B)
    (two : xs.length = 2 → W ≤ 2*Y → E ≤ X+Swing.allowance W Y)
    (three : W ≤ 26 → 17 ≤ Y → xs.length = 3 → E ≤ X+21)
    (rounded : R + 2*(runPairs xs ys:ℤ) - 2*xs.length*(ys.length:ℤ) ≤ B)
    (limit : PairLimit xs T)
    (gap : (ys.length:ℤ) ≤ xs.length+l+r)
    (rev : (xs.length:ℤ) ≤ ys.length+b-(F+1)/2) (charge : C ≤ 8*G) :
    peakFail R T S W X Y b δ B h c E F l r C = false := by
  apply Bool.eq_false_iff.mpr
  intro scan
  obtain ⟨bounds,all⟩ := Bool.and_eq_true_iff.mp scan
  obtain ⟨hp,cp,ep,fp⟩ := of_decide_eq_true bounds
  obtain ⟨p,lp⟩ := x.min_count e hp ep
  obtain ⟨u,lu⟩ := y.min_count f cp fp
  rw [mul_assoc] at ordinary
  have cap : (xs.length:ℤ)*ys.length ≤ (B-δ)/2 - minimumPairs E F h c := by
    have := minimum_lower x y e f
    omega
  have i := between all lp ((Int.le_ediv_iff_mul_le (by omega)).mpr
    ((mul_le_mul_of_nonneg_left lu (by omega)).trans cap))
  rw [Bool.or_eq_true,Bool.or_eq_true] at i
  rcases i with (bad|bad)|pairs
  · obtain ⟨size,len,low⟩ := of_decide_eq_true bad
    exact low.not_ge (two (by omega) size)
  · obtain ⟨size,big,len,low⟩ := of_decide_eq_true bad
    exact low.not_ge (three size big (by omega))
  have j := between pairs (max_le lu (by omega)) (le_min gap ((Int.le_ediv_iff_mul_le (by omega)).mpr
    (by rw [mul_comm]; exact cap)))
  let P : ℤ := xs.length
  let Q : ℤ := ys.length
  have safe (z : ℤ) (lower : P*Q+z ≤ (runPairs xs ys:ℤ)) :
      ¬(B < 4*P*Q+2*z+δ ∨ B < R+2*z ∨ 8*B < C+8*(2*P*Q-min P S*Q+2*z)) := by
    rw [mul_assoc 4,mul_assoc 2]
    rw [mul_assoc 2] at rounded
    unfold P Q at *
    omega
  rcases Bool.or_eq_true_iff.mp j with quick|full
  · exact safe _ (x.peel_minimum y e f) (of_decide_eq_true quick)
  obtain ⟨t,lo,hi,fit,cost⟩ := x.peak_minimum y limit e f (by omega)
  rcases Bool.or_eq_true_iff.mp (between full lo hi) with bad|bad
  · exact (of_decide_eq_true bad).not_ge fit
  exact safe _ cost (of_decide_eq_true bad)

end SquareFold.Large.Parts

namespace SquareFold.Units
open Middle Large

theorem cap26_mono {y E E' d d' : ℤ} (a : E' ≤ E) (c : d ≤ d') :
    cap26 y E d ≤ cap26 y E' d' := by
  unfold cap26
  split_ifs <;> omega

theorem link_accept (s t : Finset ℤ) {xs ys : List ℕ} {W q x y k B H M E F : ℤ} :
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
    (W ≤ 26 → 17 ≤ y → Parts xs (cap26 y E d)) →
    (xs.length = 2 → W ≤ 2*y → E ≤ d+Swing.allowance W y) →
    (W ≤ 26 → 17 ≤ y → xs.length = 3 → E ≤ d+21) →
    (W ≤ 2*y → PairLimit xs (d+Swing.allowance W y)) →
    2*((q-x)*r-q)+a+b-(a-x)*k + 2*(runPairs xs ys:ℤ) - 2*xs.length*(ys.length:ℤ) ≤ B →
    p.credit + Bonus.supplement s t + 2*(runPairs xs ys:ℤ) -
      min (xs.length:ℤ) (q-p.g)*(ys.length:ℤ) + edgeSaving k x p.g (Bonus.longD s t).card ≤ B →
    linked W q x y k B H M l r E F = false := by
  intro p l r a b d h c eq num nx sing px py e f ordinary gap rev old more two three pairs rounded improved
  unfold linked
  refine Bool.or_eq_false_iff.mpr ⟨old,?_⟩
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨large,all⟩ := Bool.and_eq_true_iff.mp bad
  have limit := pairs (of_decide_eq_true large)
  have x' : Parts xs (peakCap W h y E d) := by
    unfold peakCap
    split
    · rename_i ok
      exact ⟨px.pos,fun i m => le_min (px.cap i m) ((more ok.1 ok.2).cap i m)⟩
    exact px
  obtain ⟨lo,hi,bill⟩ := Bonus.link_price s t eq num nx sing
  let G := p.credit + Bonus.supplement s t + edgeSaving k x p.g (Bonus.longD s t).card
  have posted : G + 2*(runPairs xs ys:ℤ) - min (xs.length:ℤ) (q-p.g)*(ys.length:ℤ) ≤ B := by
    unfold G
    omega
  let safe := fun {C : ℤ} => x'.peak_accept (C := C) py e f ordinary posted two three rounded limit gap rev
  rcases Bool.or_eq_true_iff.mp (Middle.between all lo hi) with fail|fail
  · have fst : fastPrice q x y k l r ≤ 8*G := by
      have fast : fastPrice q x y k l r ≤ 8*(p.credit + Bonus.supplement s t) :=
        Bonus.fast_price s t eq num nx sing
      unfold G edgeSaving
      split <;> omega
    exact Bool.noConfusion ((safe fst).symm.trans fail)
  exact Bool.noConfusion ((safe (mul_le_mul_of_nonneg_left bill (by decide : (0:ℤ) ≤ 8))).symm.trans fail)

end SquareFold.Units
