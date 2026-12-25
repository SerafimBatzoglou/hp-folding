module

public import SquareFold.Statement
public import SquareFold.Thirteen
public import SquareFold.SurplusBridge

/-! Direct guarantees for actual words. The existence proof for the
plans uses choice. This result does not include a running-time bound. -/
@[expose] public section
namespace SquareFold
open SquareHP

namespace Middle

theorem target_cut : (List.finRange 292).all (fun i =>
    !pending i || decide ((entry i).2 ≤ 159)) = true := by decide +kernel

theorem large_target {i : Fin 292} (big : 160 ≤ (entry i).2) : pending i = false := by
  have h := List.all_eq_true.mp target_cut i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact h.resolve_right (by omega)

end Middle

/-- A union of proved ranges. The last alternative retains every
proved intermediate request below the uniform cutoff. -/
def Covered (w : Word) : Prop :=
  budget w ≤ 31 ∨ 461 ≤ budget w ∨
    (61 ≤ budget w ∧ ∃ i, entry i = (request (budget w),target (budget w)) ∧
      Middle.pending i = false)

theorem covered_parities {w : Word} (h : lo w ≤ 14 ∨ 230 ≤ lo w) : Covered w := by
  have e := budget_le w
  have z : 2*lo w+1 ≤ cap w ∧ cap w ≤ 2*lo w+2 := by unfold cap; split <;> omega
  rcases h with small|big
  · exact Or.inl (by omega)
  right
  left
  unfold budget special
  split <;> omega

theorem Plans.Budgeted.competes {p : Plans} (a : p.Budgeted)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : Covered w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  have e := budget_bound g
  have d := budget_le w
  rw [Plans.run]
  split
  · rename_i large
    have := a.toCorrected.toRegrouped.toCentered.toBasic.large w large
    have := restore (p.large w) (selected_sub w (cap w))
    omega
  rename_i below
  split
  · rename_i mid
    have done : ∃ i, entry i = (request (budget w),target (budget w)) ∧
        Middle.pending i = false := by
      rcases h with tiny|high|⟨_,ok⟩
      · omega
      · have t : budget w ≤ 900 := by unfold cap at d; split at d <;> omega
        obtain ⟨i,eq⟩ := finite_cover mid t
        exact ⟨i,eq,Middle.large_target (by rw [eq]; dsimp only [target]; omega)⟩
      exact ok
    obtain ⟨i,eq,ok⟩ := done
    have b := a.earned (w := w) ok
    rw [eq] at b
    have v : target (budget w) ≤ (p.middle w (request (budget w))).score :=
      (b ((request_le mid).trans d)).trans (restore _ (selected_sub w _))
    rw [target_iff] at v
    omega
  rename_i short
  rw [sm]
  by_cases tiny : lo w ≤ 14
  · exact Circle.Search.requested_fourteen w tiny g
  have bound : budget w ≤ 31 := by rcases h with h|h|h; exact h; omega; exact (short h.1).elim
  rw [smallSearch,ite_eq_right (by omega)]
  have := Circle.Search.eleven (w := w) (by omega)
  omega

theorem covered_words :
    ∃ p : Plans, p.Budgeted ∧ ∀ w, Covered w →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        ∀ q, legal w q → 69 * contacts w q ≤ 200 * contacts w f.pos := by
  obtain ⟨base,draw,restore,g⟩ := budgeted_exists
  let p := regroup (Circle.interval Circle.Search.pick) base draw restore base
  have a : p.Budgeted := g _ _
  refine ⟨p,a,fun w h => ⟨Binary.normalized (p.run w),Binary.roundtrip _,walk_ok _,?_⟩⟩
  intro q legalQ
  rw [contacts_score,Binary.preserves]
  change 69 * contacts w (asFold q legalQ).pos ≤ _
  rw [contacts_score]
  exact a.competes rfl w h (asFold q legalQ)

end SquareFold
