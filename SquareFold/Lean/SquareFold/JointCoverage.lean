module

public import SquareFold.DirectedPaid
public import SquareFold.Statement

/-! Two families at a common request suffice for the whole large
range and the 122 middle entries with the basic arithmetic test. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Plans

structure Basic (p : Plans) : Prop where
  inserts : p.InsertionRules
  centers : p.CenterRule

theorem basic_of_winner {base draw : Candidate} (seed : Seeded base) (pay : PaysWinner draw)
    (interval : (w : Word) → Fold w) (other : Candidate) :
    (combinedPlans interval base (combine draw other)).Basic :=
  ⟨combined_insertions seed, combined_centers seed (difficult_of_alignments
    (alignments_of_parts (arcs_of_drawings (drawings_of_scores (scores_of_winner pay)))))⟩

namespace Basic
variable {p : Plans} {w : Word} {c : ℕ} {f : Fold w} {e : Bool}

theorem obligation (a : p.Basic) (h : p.Request c f e) : Obligation c f false := by
  have prices : PriceObligation c f false :=
    ⟨⟨cut_le _ _ _ false (a.inserts h false),cut_le _ _ _ true (a.inserts h true),
        a.centers h⟩,by simp⟩
  exact obligation_of_cuts h.fit.2 (by have := h.fit.1; omega) (cut_of_price prices)

theorem drawings (a : p.Basic) : p.Drawings :=
  fun w h => at_cap w _ (a.obligation (.large w h))

theorem large (a : p.Basic) : p.Large := large_of_drawings a.drawings

theorem easy (a : p.Basic) {i : Fin 292} (ok : SquareFold.Middle.easy i = true)
    (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  have group : SquareFold.Middle.finer i = false := by
    simp [SquareFold.Middle.finer,SquareFold.Middle.detailed,ok]
  by_contra! short
  obtain ⟨⟨prd⟩,_⟩ := a.obligation (.mid i group w fit short)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  exact short.not_ge (SquareFold.Middle.earned fit pop ok _
    (prd.ledger ord (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt)))

theorem against_large (a : p.Basic) (h : 450 ≤ lo w) :
    legal w (p.run w).pos ∧
      ∀ q, legal w q → 69 * contacts w q ≤ 200 * contacts w (p.run w).pos := by
  refine ⟨walk_ok _,?_⟩
  intro q legalq
  rw [contacts_score,run,ite_eq_left h]
  change 69 * contacts w (asFold q legalq).pos ≤ _
  rw [contacts_score]
  have u := (asFold q legalq).le_optimum.trans ((optimum_bound w).trans (budget_le w))
  have r := restore (p.large w) (selected_sub w (cap w))
  exact (Nat.mul_le_mul_left 69 u).trans ((a.large w h).trans (Nat.mul_le_mul_left 200 r))

end Basic
end Plans

/-- Only the score consequences. This theorem imposes no machine
hypothesis and makes no claim that classical choice is efficient. -/
theorem joint_coverage :
    ∃ base draw : Candidate, Seeded base ∧ PaysWinner draw ∧
      ∀ (interval : (w : Word) → Fold w) (other : Candidate),
        let p := combinedPlans interval base (combine draw other)
        p.Basic ∧ p.Large ∧
          ∀ (i : Fin 292), Middle.easy i = true → ∀ w, (entry i).1 ≤ cap w →
            (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,seed⟩ := seeded_exists
  obtain ⟨draw,pay⟩ := Directed.winner_exists
  refine ⟨base,draw,seed,pay,?_⟩
  intro interval other
  have a := Plans.basic_of_winner seed pay interval other
  exact ⟨a,a.large,fun _ ok _ fit => a.easy ok fit⟩

end SquareFold
