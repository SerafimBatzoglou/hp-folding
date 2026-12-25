module

public import SquareFold.SwingBridge
public import SquareFold.TwinAccept
public import SquareFold.Twin21

/-! Add request 122 and certify the decoded walk at all paid targets. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle

def afterTwin (i : Fin 292) :=
  afterSwing i && decide (i ≠ 21)

theorem twin_list :
    ((List.finRange 292).filter afterTwin).map Fin.val =
      List.range 15 ++ [19,290,291] := by decide +kernel

theorem afterTwin_count :
    ((List.finRange 292).filter afterTwin).length = 18 ∧
    ((List.finRange 292).filter fun i => !afterTwin i).length = 274 := by decide +kernel

theorem twin_cut : (List.finRange 292).all (fun i =>
    !afterTwin i || decide ((entry i).2 ≤ 36 ∨ (entry i).2 = 41)) = true := by
  decide +kernel

theorem twin_target {i : Fin 292}
    (big : 42 ≤ (entry i).2 ∨ (37 ≤ (entry i).2 ∧ (entry i).2 ≤ 40)) :
    afterTwin i = false := by
  have h := List.all_eq_true.mp twin_cut i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact h.resolve_right (by omega)

end Middle

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithSwing.twin_paid (a : p.WithSwing)
    (ok : SquareFold.Middle.TwinScan.test i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.Scan.chosen fit pop ok
  have bound := comp.swing_score (twins_sound _) (a.swing w _) ⟨a.mass w _,a.blocks w _⟩
    (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.priority w _) (a.both w _) (a.actual w _) (a.prior w _) test
  unfold score at bound
  omega

theorem WithSwing.twin_earned (a : p.WithSwing)
    (ok : SquareFold.Middle.afterTwin i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterSwing i with
  | false => exact a.swing_earned e fit
  | true =>
    apply a.twin_paid _ fit
    have h : i = 21 := by simpa [SquareFold.Middle.afterTwin,e] using ok
    subst i
    exact SquareFold.Middle.TwinScan.case21

def AfterTwin (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterTwin i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithSwing.twin_finish (a : p.WithSwing) (r : p.AfterTwin) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterTwin i with
  | false => exact a.twin_earned e fit
  | true => exact r i e w fit g

end Plans

theorem twin_plans :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterTwin i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,g⟩ := swing_exists
  have a := g line base
  exact ⟨_,a.toWithMass.toWithBlocks.toWithBoth.toWithPriority.toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.twin_earned n b⟩

def CoveredTwin (w : Word) : Prop :=
  budget w ≤ 31 ∨ (119 ≤ budget w ∨ (105 ≤ budget w ∧ budget w ≤ 115)) ∨
    (61 ≤ budget w ∧ ∃ i, entry i = (request (budget w),target (budget w)) ∧
      Middle.afterTwin i = false)

theorem covered_twin {w : Word} (h : lo w ≤ 14 ∨ (52 ≤ lo w ∧ lo w ≤ 56) ∨ 59 ≤ lo w) : CoveredTwin w := by
  rcases h with tiny|big
  · exact Or.inl (by have := budget_le w; unfold cap at this; split at this <;> omega)
  right
  left
  unfold budget special cap
  split_ifs <;> omega

theorem Plans.WithSwing.twin_competes {p : Plans} (a : p.WithSwing)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredTwin w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  by_cases z : CoveredPriority w
  · exact a.toWithMass.toWithBlocks.toWithBoth.toWithPriority.competes sm w z g
  have top : budget w < 261 := lt_of_not_ge fun u => z (Or.inr (Or.inl u))
  rcases h with tiny|high|⟨mid,i,eq,ok⟩
  · exact (z (Or.inl tiny)).elim
  · obtain ⟨i,eq⟩ := finite_cover (show 61 ≤ budget w by omega) (by omega)
    have ok := SquareFold.Middle.twin_target (i := i) (by rw [eq]; dsimp only [target]; omega)
    exact payment_suffices (by omega) (by omega) eq (a.twin_earned ok) g
  exact payment_suffices mid (by omega) eq (a.twin_earned ok) g

theorem twin_words :
    ∃ p : Plans, p.WithSwing ∧ ∀ w, CoveredTwin w →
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
  exact a.twin_competes rfl w h (asFold q legalQ)

theorem twin_parities :
    ∃ p : Plans, p.WithSwing ∧ ∀ w, (lo w ≤ 14 ∨ (52 ≤ lo w ∧ lo w ≤ 56) ∨ 59 ≤ lo w) →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        (69 * optimum w + 199) / 200 ≤ contacts w f.pos := by
  obtain ⟨p,a,b⟩ := twin_words
  refine ⟨p,a,fun w h => ?_⟩
  obtain ⟨f,e,l,k⟩ := b w (covered_twin h)
  let g := (best_exists w).choose
  have z := k g.pos (walk_ok g)
  rw [contacts_score] at z
  change 69 * optimum w ≤ _ at z
  exact ⟨f,e,l,by omega⟩

end SquareFold
