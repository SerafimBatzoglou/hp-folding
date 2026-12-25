module

public import SquareFold.SwingPlans
public import SquareFold.Swing20

/-! Add request 119 and certify the decoded walk at all paid targets. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle

def afterSwing (i : Fin 292) :=
  afterCount i && decide (i ≠ 20)

theorem swing_list :
    ((List.finRange 292).filter afterSwing).map Fin.val =
      List.range 15 ++ [19,21,290,291] := by decide +kernel

theorem afterSwing_count :
    ((List.finRange 292).filter afterSwing).length = 19 ∧
    ((List.finRange 292).filter fun i => !afterSwing i).length = 273 := by decide +kernel

theorem swing_cut : (List.finRange 292).all (fun i =>
    !afterSwing i || decide ((entry i).2 ≤ 36 ∨ (entry i).2 = 41 ∨ (entry i).2 = 43)) = true := by
  decide +kernel

theorem swing_target {i : Fin 292}
    (big : (entry i).2 = 42 ∨ 44 ≤ (entry i).2 ∨ (37 ≤ (entry i).2 ∧ (entry i).2 ≤ 40)) :
    afterSwing i = false := by
  have h := List.all_eq_true.mp swing_cut i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact h.resolve_right (by omega)

end Middle

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithSwing.swing_paid (a : p.WithSwing)
    (ok : SquareFold.Middle.SwingScan.test i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.Scan.chosen fit pop ok
  have bound := comp.swing_score (swing_sound _) (a.swing w _) ⟨a.mass w _,a.blocks w _⟩
    (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.priority w _) (a.both w _) (a.actual w _) (a.prior w _) test
  unfold score at bound
  omega

theorem WithSwing.swing_earned (a : p.WithSwing)
    (ok : SquareFold.Middle.afterSwing i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterCount i with
  | false => exact a.toWithMass.counted_earned e fit
  | true =>
    apply a.swing_paid _ fit
    have h : i = 20 := by simpa [SquareFold.Middle.afterSwing,e] using ok
    subst i
    exact SquareFold.Middle.SwingScan.case20

def AfterSwing (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterSwing i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithSwing.swing_finish (a : p.WithSwing) (r : p.AfterSwing) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterSwing i with
  | false => exact a.swing_earned e fit
  | true => exact r i e w fit g

end Plans

theorem swing_plans :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterSwing i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,g⟩ := swing_exists
  have a := g line base
  exact ⟨_,a.toWithMass.toWithBlocks.toWithBoth.toWithPriority.toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.swing_earned n b⟩

def CoveredSwing (w : Word) : Prop :=
  budget w ≤ 31 ∨ ((119 ≤ budget w ∧ budget w ≤ 121) ∨ 125 ≤ budget w ∨ (105 ≤ budget w ∧ budget w ≤ 115)) ∨
    (61 ≤ budget w ∧ ∃ i, entry i = (request (budget w),target (budget w)) ∧
      Middle.afterSwing i = false)

theorem covered_swing {w : Word} (h : lo w ≤ 14 ∨ (52 ≤ lo w ∧ lo w ≤ 56) ∨ lo w = 59 ∨ 62 ≤ lo w) : CoveredSwing w := by
  rcases h with tiny|big
  · exact Or.inl (by have := budget_le w; unfold cap at this; split at this <;> omega)
  right
  left
  unfold budget special cap
  split_ifs <;> omega

theorem Plans.WithSwing.swing_competes {p : Plans} (a : p.WithSwing)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredSwing w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  by_cases z : CoveredPriority w
  · exact a.toWithMass.toWithBlocks.toWithBoth.toWithPriority.competes sm w z g
  have top : budget w < 261 := lt_of_not_ge fun u => z (Or.inr (Or.inl u))
  rcases h with tiny|high|⟨mid,i,eq,ok⟩
  · exact (z (Or.inl tiny)).elim
  · obtain ⟨i,eq⟩ := finite_cover (show 61 ≤ budget w by omega) (by omega)
    have ok := SquareFold.Middle.swing_target (i := i) (by rw [eq]; dsimp only [target]; omega)
    exact payment_suffices (by omega) (by omega) eq (a.swing_earned ok) g
  exact payment_suffices mid (by omega) eq (a.swing_earned ok) g

theorem swing_words :
    ∃ p : Plans, p.WithSwing ∧ ∀ w, CoveredSwing w →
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
  exact a.swing_competes rfl w h (asFold q legalQ)

theorem swing_parities :
    ∃ p : Plans, p.WithSwing ∧ ∀ w, (lo w ≤ 14 ∨ (52 ≤ lo w ∧ lo w ≤ 56) ∨ lo w = 59 ∨ 62 ≤ lo w) →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        (69 * optimum w + 199) / 200 ≤ contacts w f.pos := by
  obtain ⟨p,a,b⟩ := swing_words
  refine ⟨p,a,fun w h => ?_⟩
  obtain ⟨f,e,l,k⟩ := b w (covered_swing h)
  let g := (best_exists w).choose
  have z := k g.pos (walk_ok g)
  rw [contacts_score] at z
  change 69 * optimum w ≤ _ at z
  exact ⟨f,e,l,by omega⟩

end SquareFold
