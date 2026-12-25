module

public import SquareFold.DualCutScan
public import SquareFold.SlotPrice

/-! The short counts can cost one opening each. After charging
those two openings the remaining linear and mixed terms are
nonnegative on the stated range. -/
@[expose] public section
namespace SquareFold.Middle.Matrix
variable {q : ℤ} (p : Matrix q)

theorem stop_upper : p.stops ≤ min (p.f-p.n) (p.g-p.m)+p.c+p.d := by
  have := p.hc
  have := p.hd
  unfold stops
  dsimp only
  split <;> omega

theorem dual_bill :
    dualBill q (p.A+p.n) (p.B+p.m) p.n p.m p.f p.g ≤ p.credit := by
  unfold dualBill
  dsimp only
  split
  case isFalse => exact p.corner_bill
  refine max_le p.corner_bill ?_
  rename_i big
  have z0 : 0 ≤ p.singles := by unfold singles; omega
  have first : p.alternative ≤ max p.main p.alternative := le_max_right _ _
  have alt : (q-p.f-p.i)*(q-p.g-p.j)-p.firstFirst-p.stops ≤ p.alternative := by
    unfold alternative
    dsimp only
    omega
  have top :
      (q-p.f-p.i)*(q-p.g-p.j)-p.firstFirst-p.stops +
      (p.f*p.g+p.second-p.firstFirst-min (p.f-p.n) (p.g-p.m)) + 2*p.z ≤ p.credit := by
    unfold credit
    omega
  have a := p.sizeX
  have b := p.sizeY
  have c := mul_nonneg p.hc (show 0 ≤ p.g+p.B+(p.B+p.m)-3 by have := p.hb; omega)
  have d := mul_nonneg p.hd (show 0 ≤ p.f+p.A+(p.A+p.n)-3 by have := p.ha; omega)
  unfold doublePrice
  simp only [add_sub_cancel_right]
  unfold second firstFirst at top
  rw [show q-p.f-p.i = p.f+p.c+p.A by omega,show q-p.g-p.j = p.g+p.d+p.B by omega] at top
  linarith only [top,p.stop_upper,c,d,mul_nonneg p.hc p.hd,a,b]

end SquareFold.Middle.Matrix

namespace SquareFold.Units.Bonus
open Middle

theorem dual_price (s t : Finset ℤ) {q x y k : ℤ}
    (eq : q = (marks s t).card) (num : y = (pairs t).card)
    (nx : x = (pairs s).card) (sing : k = 2*(count t:ℤ)-t.card) :
    let p := matrix s t
    0 ≤ p.g ∧ p.g ≤ min x (min (q-(p.A+p.n)) (q/2)) ∧
    dualTrial q x y k (p.A+p.n) (p.B+p.m) p.g ≤ p.credit+supplement s t := by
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
  unfold dualTrial
  dsimp only
  refine le_trans (leastTo_le (j := p.n) p.hn (by omega)) ?_
  refine le_trans (leastOver_le (j := p.f) (by omega) (by omega)) ?_
  refine le_trans (leastOver_le (j := p.m) (by have := p.hm; omega) (by omega)) ?_
  split
  · omega
  exact add_le_add p.dual_bill (le_trans (leastOver_le a (by omega)) (corner_extra s t rfl num nx sing))

end SquareFold.Units.Bonus
