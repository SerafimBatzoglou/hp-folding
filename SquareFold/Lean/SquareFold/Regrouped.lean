module

public import SquareFold.PriorWinner

/-! Cover every non-finer middle index with the same candidates
as the large range, adding the best restored trial. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

def regroup (interval : (w : Word) → Fold w) (base draw restore other : Candidate) :=
  combinedPlans interval base (combine draw (combine restore other))

namespace Plans

structure Regrouped (p : Plans) : Prop extends Centered p where
  rest : p.Rest

variable {base draw restore other : Candidate} {interval : (w : Word) → Fold w}

theorem all_prior (pay : Prior.Pays restore) (w : Word) (c : ℕ)
    (h : units (arms w c).2 < units (arms w c).1) :
    Prior.Paid (arms_disjoint w c) h (fun _ => Prior.rule (arms_disjoint w c) h)
      (score c ((regroup interval base draw restore other).middle w c)) := by
  let f := (regroup interval base draw restore other).middle w c
  intro u k hk
  have z := (Prior.best_max (arms_disjoint w c) h u hk).trans (pay w c h)
  have m : score c (restore w c) ≤ score c f := by
    change _ ≤ score c (combine base (combine draw (combine restore other)) w c)
    unfold combine
    rw [select_score,select_score,select_score]
    exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have l : (paid (restore w c) (selected w c):ℤ) ≤ score c f := (le_max_right _ _).trans m
  unfold f at l
  exact z.trans (by omega)

theorem prior_payments (pay : Prior.Pays restore) :
    (regroup interval base draw restore other).PriorPayments := by
  intro i _ w _ c f _ h
  exact all_prior pay w c h

theorem regrouped_of_winners (seed : Seeded base) (t : PaysWinner draw) (pay : Prior.Pays restore)
    (interval : (w : Word) → Fold w) (other : Candidate) :
    (regroup interval base draw restore other).Regrouped :=
  ⟨centered_of_winner seed t _ _, rest_of_prior seed
    (prior_payments (base := base) (draw := draw) (other := other) (interval := interval) pay)⟩

variable {p : Plans}

theorem Regrouped.paid (a : p.Regrouped) {i : Fin 292} (n : SquareFold.Middle.finer i = false)
    {w : Word} (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ SquareFold.paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  by_contra! short
  have f : Flag (arms w (entry i).1).1 (arms w (entry i).1).2 (score (entry i).1 (p.middle w (entry i).1)) :=
    by
      cases e : SquareFold.Middle.covered i with
      | true => exact (short.not_ge (a.toCentered.earned e fit)).elim
      | false => exact a.rest i (by simp [SquareFold.Middle.flagRest,e,n]) w fit short
  have p0 := a.toCentered.toBasic.obligation (.mid i n w fit short)
  exact short.not_ge (at_entry fit _ n ⟨p0.1,fun _ => f⟩)

theorem Regrouped.finish (a : p.Regrouped) (r : p.Finer) : p.Middle :=
  a.toCentered.finish a.rest r

end Plans

theorem regrouped_exists :
    ∃ base draw restore : Candidate, Seeded base ∧ PaysWinner draw ∧ Prior.Pays restore ∧
      ∀ (interval : (w : Word) → Fold w) (other : Candidate),
        (regroup interval base draw restore other).Regrouped := by
  obtain ⟨base,s⟩ := seeded_exists
  obtain ⟨draw,t⟩ := Directed.winner_exists
  obtain ⟨restore,r⟩ := Prior.winner_exists
  exact ⟨base,draw,restore,s,t,r,Plans.regrouped_of_winners s t r⟩

theorem regrouped_count :
    ((List.finRange 292).filter fun i => !Middle.finer i).length = 169 ∧
    ((List.finRange 292).filter Middle.finer).length = 123 := by decide +kernel

/-- Unconditional simultaneous geometric coverage. The witnesses
are obtained by choice and do not yet realize a tape machine. -/
theorem regrouped_witness :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.finer i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,_,_,_,g⟩ := regrouped_exists
  have a := g line base
  exact ⟨_,a.toCentered.toBasic.large,fun _ n _ b => a.paid n b⟩

end SquareFold
