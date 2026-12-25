module

public import SquareFold.TwinBridge
public import SquareFold.ExactMark8

/-! Add request 85 and certify the decoded walk at all paid targets. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle

def afterExactMark (i : Fin 292) :=
  afterTwin i && decide (i ≠ 8)

theorem exact_mark_list :
    ((List.finRange 292).filter afterExactMark).map Fin.val =
      List.range 8 ++ [9,10,11,12,13,14,19,290,291] := by decide +kernel

theorem afterExactMark_count :
    ((List.finRange 292).filter afterExactMark).length = 17 ∧
    ((List.finRange 292).filter fun i => !afterExactMark i).length = 275 := by decide +kernel

theorem exact_mark_cut : (List.finRange 292).all (fun i =>
    !afterExactMark i || decide (((entry i).2 ≤ 36 ∨ (entry i).2 = 41) ∧ (entry i).2 ≠ 30)) = true := by
  decide +kernel

theorem exact_mark_target {i : Fin 292}
    (big : (entry i).2 = 30 ∨ 42 ≤ (entry i).2 ∨ (37 ≤ (entry i).2 ∧ (entry i).2 ≤ 40)) :
    afterExactMark i = false := by
  have h := List.all_eq_true.mp exact_mark_cut i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact h.resolve_right (by omega)

end Middle

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithSwing.exact_mark_paid (a : p.WithSwing)
    (ok : SquareFold.Middle.ExactMarkScan.test i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.Scan.chosen fit pop ok
  have bound := comp.swing_score (exact_marks_sound _) (a.swing w _) ⟨a.mass w _,a.blocks w _⟩
    (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.priority w _) (a.both w _) (a.actual w _) (a.prior w _) test
  unfold score at bound
  omega

theorem WithSwing.exact_mark_earned (a : p.WithSwing)
    (ok : SquareFold.Middle.afterExactMark i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterTwin i with
  | false => exact a.twin_earned e fit
  | true =>
    apply a.exact_mark_paid _ fit
    have h : i = 8 := by simpa [SquareFold.Middle.afterExactMark,e] using ok
    subst i
    exact SquareFold.Middle.ExactMarkScan.case8

def AfterExactMark (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterExactMark i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithSwing.exact_mark_finish (a : p.WithSwing) (r : p.AfterExactMark) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterExactMark i with
  | false => exact a.exact_mark_earned e fit
  | true => exact r i e w fit g

end Plans

theorem exact_mark_plans :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterExactMark i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,g⟩ := swing_exists
  have a := g line base
  exact ⟨_,a.toWithMass.toWithBlocks.toWithBoth.toWithPriority.toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.exact_mark_earned n b⟩

def CoveredExactMark (w : Word) : Prop :=
  budget w ≤ 31 ∨ ((85 ≤ budget w ∧ budget w ≤ 86) ∨ 119 ≤ budget w ∨ (105 ≤ budget w ∧ budget w ≤ 115)) ∨
    (61 ≤ budget w ∧ ∃ i, entry i = (request (budget w),target (budget w)) ∧
      Middle.afterExactMark i = false)

theorem covered_exact_mark {w : Word} (h : lo w ≤ 14 ∨ lo w = 42 ∨ (52 ≤ lo w ∧ lo w ≤ 56) ∨ 59 ≤ lo w) : CoveredExactMark w := by
  rcases h with tiny|big
  · exact Or.inl (by have := budget_le w; unfold cap at this; split at this <;> omega)
  right
  left
  unfold budget special cap
  split_ifs <;> omega

theorem Plans.WithSwing.exact_mark_competes {p : Plans} (a : p.WithSwing)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredExactMark w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  by_cases z : CoveredPriority w
  · exact a.toWithMass.toWithBlocks.toWithBoth.toWithPriority.competes sm w z g
  have top : budget w < 261 := lt_of_not_ge fun u => z (Or.inr (Or.inl u))
  rcases h with tiny|high|⟨mid,i,eq,ok⟩
  · exact (z (Or.inl tiny)).elim
  · obtain ⟨i,eq⟩ := finite_cover (show 61 ≤ budget w by omega) (by omega)
    have ok := SquareFold.Middle.exact_mark_target (i := i) (by rw [eq]; dsimp only [target]; omega)
    exact payment_suffices (by omega) (by omega) eq (a.exact_mark_earned ok) g
  exact payment_suffices mid (by omega) eq (a.exact_mark_earned ok) g

theorem exact_mark_words :
    ∃ p : Plans, p.WithSwing ∧ ∀ w, CoveredExactMark w →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        ∀ q, legal w q → 69 * contacts w q ≤ 200 * contacts w f.pos := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,g⟩ := swing_exists
  let p := regroup (Circle.interval Circle.Search.pick) base draw restore (combine peak (combine extra (combine more (combine pair base))))
  have a : p.WithSwing := g _ _
  refine ⟨p,a,fun w h => ⟨Binary.normalized (p.run w),Binary.roundtrip _,walk_ok _,?_⟩⟩
  intro q legalQ
  rw [contacts_score,Binary.preserves]
  change 69 * contacts w (asFold q legalQ).pos ≤ _
  rw [contacts_score]
  exact a.exact_mark_competes rfl w h (asFold q legalQ)

theorem exact_mark_parities :
    ∃ p : Plans, p.WithSwing ∧ ∀ w, (lo w ≤ 14 ∨ lo w = 42 ∨ (52 ≤ lo w ∧ lo w ≤ 56) ∨ 59 ≤ lo w) →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        (69 * optimum w + 199) / 200 ≤ contacts w f.pos := by
  obtain ⟨p,a,b⟩ := exact_mark_words
  refine ⟨p,a,fun w h => ?_⟩
  obtain ⟨f,e,l,k⟩ := b w (covered_exact_mark h)
  let g := (best_exists w).choose
  have z := k g.pos (walk_ok g)
  rw [contacts_score] at z
  change 69 * optimum w ≤ _ at z
  exact ⟨f,e,l,by omega⟩

end SquareFold
