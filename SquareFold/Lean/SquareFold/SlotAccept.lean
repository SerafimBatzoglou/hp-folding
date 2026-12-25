module

public import SquareFold.CountAccept
public import SquareFold.SlotPrice
public import SquareFold.TwinAccept

/-! Use both directions of the gap bound on the same part counts. -/
@[expose] public section
namespace SquareFold.Large.Parts
open Middle
variable {xs ys : List ℕ} {W X Y b δ h c E F l r B C G : ℤ}

theorem trial_accept (x : Parts xs h) (y : Parts ys c)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ))
    (ordinary : 2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) + δ ≤ B)
    (posted : G + 2*(runPairs xs ys:ℤ) - xs.length*(ys.length:ℤ) ≤ B)
    (two : xs.length = 2 → W ≤ 2*Y → E ≤ X+Swing.allowance W Y)
    (gap : (ys.length:ℤ) ≤ xs.length+l+r)
    (rev : (xs.length:ℤ) ≤ ys.length+b-(F+1)/2) (charge : C ≤ 8*G) :
    trialFail W X Y b δ B h c E F l r C = false := by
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
  rw [mul_assoc 4] at k
  have := x.peel_minimum y e f
  omega

end SquareFold.Large.Parts

namespace SquareFold.Units
open Middle Large

theorem slot_mono {y E E' d d' : ℤ} (a : E' ≤ E) (c : d ≤ d') :
    slotCap y E d ≤ slotCap y E' d' := by
  unfold slotCap
  split_ifs <;> omega

theorem slot_accept (s t : Finset ℤ) {xs ys : List ℕ} {W q x y k B H M E F : ℤ} :
    let p := matrix s t
    let l := p.A+p.n
    let r := p.B+p.m
    let d := x-(q-l+1)/2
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
    (W = 41 → 21 ≤ y →
      (xs.length = 2 → E ≤ x-p.g+Swing.allowance W y) ∧
      Parts xs (slotCap y E (min (x-p.g) d))) →
    slots W q x y k B H M l r E F = false := by
  intro p l r d h eq num nx sing px py e f ordinary two posted gap prior rev more
  have old := exact_marks_sound W s t eq num nx sing px py e f ordinary two posted gap prior
  unfold slots
  dsimp only
  refine Bool.or_eq_false_iff.mpr ⟨old,?_⟩
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨ok,fail⟩ := Bool.and_eq_true_iff.mp bad
  obtain ⟨size,many⟩ := of_decide_eq_true ok
  obtain ⟨strong,cap⟩ := more size many
  have fast := Bonus.fast_price s t eq num nx sing
  obtain ⟨lo,hi,bill⟩ := Bonus.slot_price s t eq num nx sing
  have weak : Parts xs (min h (slotCap y E d)) :=
    ⟨px.pos,fun i m => le_min (px.cap i m)
      ((cap.cap i m).trans (slot_mono le_rfl (min_le_right _ _)))⟩
  have both : Parts xs (min h (slotCap y E (min (x-p.g) d))) :=
    ⟨px.pos,fun i m => le_min (px.cap i m) (cap.cap i m)⟩
  have two' : xs.length = 2 → W ≤ 2*y → E ≤ x-p.g+Swing.allowance W y := fun n _ => strong n
  rcases Bool.or_eq_true_iff.mp fail with bad|all
  · exact Bool.noConfusion ((weak.trial_accept py e f ordinary posted two gap rev fast).symm.trans bad)
  have cases := Middle.between all lo hi
  rcases Bool.or_eq_true_iff.mp cases with bad|bad
  · exact Bool.noConfusion ((both.trial_accept py e f ordinary posted two' gap rev fast).symm.trans bad)
  exact Bool.noConfusion ((both.trial_accept py e f ordinary posted two' gap rev
    (mul_le_mul_of_nonneg_left bill (by decide : (0:ℤ) ≤ 8))).symm.trans bad)

end SquareFold.Units
