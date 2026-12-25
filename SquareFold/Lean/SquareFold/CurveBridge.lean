module

public import SquareFold.TrimBridge
public import SquareFold.CurveBatches

/-! Preserve the witnesses while extending the accepted middle requests. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle

def afterCurve (i : Fin 292) := afterTrim i && decide (i ≠ 41)

theorem curve_list :
    ((List.finRange 292).filter afterCurve).map Fin.val =
      List.range 26 ++ [29,30,31,32,39,290,291] :=
  by decide +kernel

theorem afterCurve_count :
    ((List.finRange 292).filter afterCurve).length = 33 ∧
    ((List.finRange 292).filter fun i => !afterCurve i).length = 259 := by decide +kernel

theorem curve_cut : (List.finRange 292).all (fun i =>
    !afterCurve i || decide ((entry i).2 ≤ 61)) = true := by decide +kernel

theorem curve_target {i : Fin 292} (big : 62 ≤ (entry i).2) : afterCurve i = false := by
  have h := List.all_eq_true.mp curve_cut i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact h.resolve_right (by omega)

end Middle


namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithBoth.curve_paid (a : p.WithBoth)
    {reject : SquareFold.Middle.ChargeTest} (sound : SquareFold.Middle.WithCurve reject)
    (ok : SquareFold.Middle.Scan.both (SquareFold.Middle.chargeTest reject) i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.Scan.chosen fit pop ok
  have bound := comp.curve_score sound (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.priority w _) (a.both w _) (a.actual w _) (a.prior w _) test
  unfold score at bound
  omega

theorem WithBoth.curve_earned (a : p.WithBoth)
    (ok : SquareFold.Middle.afterCurve i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterTrim i with
  | false => exact a.trim_earned e fit
  | true =>
    have h : i = 41 := by simpa [SquareFold.Middle.afterCurve,e] using ok
    subst i
    exact a.curve_paid SquareFold.Middle.curve_sound SquareFold.Middle.Scan.curve_table fit

def AfterCurve (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterCurve i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithBoth.curve_finish (a : p.WithBoth) (r : p.AfterCurve) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterCurve i with
  | false => exact a.curve_earned e fit
  | true => exact r i e w fit g

end Plans

theorem curve_plans :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterCurve i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,g⟩ := both_exists
  have a := g line base
  exact ⟨_,a.toWithPriority.toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.curve_earned n b⟩

def CoveredCurve (w : Word) : Prop :=
  budget w ≤ 31 ∨ 177 ≤ budget w ∨
    (61 ≤ budget w ∧ ∃ i, entry i = (request (budget w),target (budget w)) ∧
      Middle.afterCurve i = false)

theorem covered_88 {w : Word} (h : lo w ≤ 14 ∨ 88 ≤ lo w) : CoveredCurve w := by
  rcases h with tiny|big
  · exact Or.inl (by have := budget_le w; unfold cap at this; split at this <;> omega)
  right
  left
  unfold budget special cap
  split_ifs <;> omega

theorem Plans.WithBoth.curve_competes {p : Plans} (a : p.WithBoth)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredCurve w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  by_cases z : CoveredPriority w
  · exact a.toWithPriority.competes sm w z g
  have top : budget w < 261 := lt_of_not_ge fun u => z (Or.inr (Or.inl u))
  rcases h with tiny|high|⟨mid,i,eq,ok⟩
  · exact (z (Or.inl tiny)).elim
  · obtain ⟨i,eq⟩ := finite_cover (show 61 ≤ budget w by omega) (by omega)
    have ok := SquareFold.Middle.curve_target (i := i) (by rw [eq]; dsimp only [target]; omega)
    exact payment_suffices (by omega) (by omega) eq (a.curve_earned ok) g
  exact payment_suffices mid (by omega) eq (a.curve_earned ok) g

theorem curve_words :
    ∃ p : Plans, p.WithBoth ∧ ∀ w, CoveredCurve w →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        ∀ q, legal w q → 69 * contacts w q ≤ 200 * contacts w f.pos := by
  obtain ⟨base,draw,restore,peak,g⟩ := both_exists
  let p := regroup (Circle.interval Circle.Search.pick) base draw restore (combine peak base)
  have a : p.WithBoth := g _ _
  refine ⟨p,a,fun w h => ⟨Binary.normalized (p.run w),Binary.roundtrip _,walk_ok _,?_⟩⟩
  intro q legalQ
  rw [contacts_score,Binary.preserves]
  change 69 * contacts w (asFold q legalQ).pos ≤ _
  rw [contacts_score]
  exact a.curve_competes rfl w h (asFold q legalQ)

theorem curve_parities :
    ∃ p : Plans, p.WithBoth ∧ ∀ w, (lo w ≤ 14 ∨ 88 ≤ lo w) →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        (69 * optimum w + 199) / 200 ≤ contacts w f.pos := by
  obtain ⟨p,a,b⟩ := curve_words
  refine ⟨p,a,fun w h => ?_⟩
  obtain ⟨f,e,l,k⟩ := b w (covered_88 h)
  let g := (best_exists w).choose
  have z := k g.pos (walk_ok g)
  rw [contacts_score] at z
  change 69 * optimum w ≤ _ at z
  exact ⟨f,e,l,by omega⟩

end SquareFold
