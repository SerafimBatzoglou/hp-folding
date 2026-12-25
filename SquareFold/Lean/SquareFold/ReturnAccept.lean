module

public import SquareFold.ShiftScan
public import SquareFold.ReturnWitness
public import SquareFold.DualCutAccept
public import SquareFold.ReturnPrice

/-! Accept the actual pair of partitions using the return price and both cuts. -/
@[expose] public section
namespace SquareFold.Large.Parts
open Middle
variable {xs ys : List ℕ} {S W X Y b δ h c E F l r B C G : ℤ}

theorem return_accept (x : Parts xs h) (y : Parts ys c)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ))
    (ordinary : 2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) + δ ≤ B)
    (posted : G + 2*(runPairs xs ys:ℤ) - min (xs.length:ℤ) S*(ys.length:ℤ) ≤ B)
    (two : xs.length = 2 → W ≤ 2*Y → E ≤ X+Swing.allowance W Y)
    (gap : (ys.length:ℤ) ≤ xs.length+l+r)
    (rev : (xs.length:ℤ) ≤ ys.length+b-(F+1)/2) (charge : C ≤ 8*G) :
    returnFail S W X Y b δ B h c E F l r C = false := by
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
  rw [Bool.or_eq_true] at i
  rcases i with bad|more
  · obtain ⟨size,len,low⟩ := of_decide_eq_true bad
    exact low.not_ge (two (by omega) size)
  have j := between more (max_le lu (by omega)) (le_min gap ((Int.le_ediv_iff_mul_le (by omega)).mpr
    (by rw [mul_comm]; exact cap)))
  have k := of_decide_eq_true j
  rw [mul_assoc 4,mul_assoc 2] at k
  have := x.peel_minimum y e f
  omega

end SquareFold.Large.Parts

namespace SquareFold.Units
open Middle Large

theorem cap34_mono {y E E' d d' : ℤ} (a : E' ≤ E) (c : d ≤ d') :
    cap34 y E d ≤ cap34 y E' d' := by
  unfold cap34
  split_ifs <;> omega

theorem returns_accept (s t : Finset ℤ) {xs ys : List ℕ} {c W q x y k B H M E F : ℤ} :
    let p := matrix s t
    let l := p.A+p.n
    let r := p.B+p.m
    let h := retained W x y H q l
    q = (marks s t).card → y = (pairs t).card → x = (pairs s).card →
    k = 2*(count t:ℤ)-t.card →
    Parts xs h → Parts ys (balanced W (E+q+r-x) (F+q+l) x k M) →
    E ≤ (xs.sum:ℤ) → F ≤ (ys.sum:ℤ) →
    2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) +
      max 0 ((E+q+r-x)+(y+k)-((E+q+r-x)-x)*k) ≤ B →
    (xs.length = 2 → W ≤ 2*y → E ≤ x+Swing.allowance W y) →
    p.credit + Bonus.supplement s t + 2*(runPairs xs ys:ℤ) - xs.length*(ys.length:ℤ) ≤ B →
    (ys.length:ℤ) ≤ xs.length+l+r →
    sparse W q x y k B H M l r E F = false →
    (xs.length:ℤ) ≤ ys.length+(y+k)-(F+1)/2 →
    Parts ys c →
    (W ≤ 34 → 22 ≤ y →
      Parts xs (cap34 y E (min (x-p.g) (x-(q-l+1)/2)))) →
    (xs.length = 2 → W ≤ 2*y → E ≤ min (x-p.g) (x-(q-l+1)/2)+Swing.allowance W y) →
    p.credit + Bonus.supplement s t + 2*(runPairs xs ys:ℤ) -
      min (xs.length:ℤ) (q-p.g)*(ys.length:ℤ) ≤ B →
    returnedTest W c q x y k B H M l r E F = false := by
  intro p l r h eq num nx sing px py e f ordinary two posted gap prior rev cap more strong improved
  have old := exact_marks_sound W s t eq num nx sing px py e f ordinary two posted gap prior
  unfold returnedTest
  dsimp only
  refine Bool.or_eq_false_iff.mpr ⟨old,?_⟩
  have fast := Bonus.fast_price s t eq num nx sing
  obtain ⟨lo,hi,bill⟩ := Bonus.dual_price s t eq num nx sing
  let d := x-(q-l+1)/2
  have tight (t : ℤ) (ht : min (x-p.g) d ≤ t) : Parts xs (finalCap W h y E t) := by
    unfold finalCap
    split
    · rename_i ok
      have z := more ok.1 ok.2
      exact ⟨px.pos,fun i m => le_min (px.cap i m)
        ((z.cap i m).trans (cap34_mono le_rfl ht))⟩
    exact px
  have weak := tight d (min_le_right _ _)
  have both := tight _ le_rfl
  have twoD : xs.length = 2 → W ≤ 2*y → E ≤ d+Swing.allowance W y := by
    intro m t
    have := strong m t
    omega
  refine Bool.or_eq_false_iff.mpr ⟨weak.trial_accept cap e f ordinary posted twoD gap rev fast,?_⟩
  apply Bool.eq_false_iff.mpr
  intro all
  have failed := Middle.between all lo hi
  rcases Bool.or_eq_true_iff.mp failed with bad|bad
  · exact Bool.noConfusion ((both.return_accept cap e f ordinary improved strong gap rev fast).symm.trans bad)
  exact Bool.noConfusion ((both.return_accept cap e f ordinary improved strong gap rev
    (mul_le_mul_of_nonneg_left bill (by decide : (0:ℤ) ≤ 8))).symm.trans bad)

end SquareFold.Units
