module

public import SquareFold.PriorGains
public import SquareFold.SpacedBridge

/-! Request the per-shift drawing estimates only at the still
uncovered flag indices and only if the candidate falls short. -/
@[expose] public section
namespace SquareFold.Plans
open SquareHP SquareFold.Units
open SquareFold.Middle (flagRest)

def PriorPayments (p : Plans) : Prop :=
  ∀ i, flagRest i = true → ∀ w, (entry i).1 ≤ cap w →
    let c := (entry i).1
    let f := p.middle w c
    paid f (selected w c) < (entry i).2 →
    ∀ h : units (arms w c).2 < units (arms w c).1,
      Prior.Paid (arms_disjoint w c) h (fun _ => Prior.rule (arms_disjoint w c) h) (score c f)

theorem rest_of_prior {base other : Candidate} {interval : (w : Word) → Fold w}
    (seed : Seeded base) (t : (combinedPlans interval base other).PriorPayments) :
    (combinedPlans interval base other).Rest := by
  intro i ok w fit c f short
  have z : SquareFold.Middle.finer i = false := by
    simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp ok).2
  have p := Request.joint (other := other) (interval := interval) (.mid i z w fit short) seed
  exact Prior.flag_of_paid (Alignment.arm_sides w c) (arms_disjoint w c) p (t i ok w fit short)

end SquareFold.Plans
