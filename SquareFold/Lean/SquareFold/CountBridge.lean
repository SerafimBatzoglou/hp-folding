module

public import SquareFold.SparseBridge
public import SquareFold.Count15
public import SquareFold.Count16

/-! Exact concentration at fixed counts closes two further requests. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle

def afterCount (i : Fin 292) :=
  afterSparse i && decide (i ≠ 15 ∧ i ≠ 16)

theorem counted_list :
    ((List.finRange 292).filter afterCount).map Fin.val =
      List.range 15 ++ [19,20,21,290,291] := by decide +kernel

theorem afterCount_count :
    ((List.finRange 292).filter afterCount).length = 20 ∧
    ((List.finRange 292).filter fun i => !afterCount i).length = 272 := by decide +kernel

theorem counted_cut : (List.finRange 292).all (fun i =>
    !afterCount i || decide ((entry i).2 ≤ 36 ∨ (41 ≤ (entry i).2 ∧ (entry i).2 ≤ 43))) = true := by
  decide +kernel

theorem counted_target {i : Fin 292}
    (big : 44 ≤ (entry i).2 ∨ (37 ≤ (entry i).2 ∧ (entry i).2 ≤ 40)) :
    afterCount i = false := by
  have h := List.all_eq_true.mp counted_cut i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact h.resolve_right (by omega)

end Middle

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithMass.counted_paid (a : p.WithMass)
    (ok : SquareFold.Middle.Count.test i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.Scan.chosen fit pop ok
  have bound := comp.refined_score (count_refines _) ⟨a.mass w _,a.blocks w _⟩
    (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.priority w _) (a.both w _) (a.actual w _) (a.prior w _) test
  unfold score at bound
  omega

theorem WithMass.counted_earned (a : p.WithMass)
    (ok : SquareFold.Middle.afterCount i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterSparse i with
  | false => exact a.sparse_earned e fit
  | true =>
    apply a.counted_paid _ fit
    have h : i = 15 ∨ i = 16 := by
      simp [SquareFold.Middle.afterCount,e] at ok
      tauto
    rcases h with rfl|rfl
    · exact SquareFold.Middle.Count.case15
    exact SquareFold.Middle.Count.case16

def AfterCount (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterCount i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithMass.counted_finish (a : p.WithMass) (r : p.AfterCount) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterCount i with
  | false => exact a.counted_earned e fit
  | true => exact r i e w fit g

end Plans

theorem counted_plans :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterCount i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,extra,more,g⟩ := mass_exists
  have a := g line base
  exact ⟨_,a.toWithBlocks.toWithBoth.toWithPriority.toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.counted_earned n b⟩

def CoveredCount (w : Word) : Prop :=
  budget w ≤ 31 ∨ (125 ≤ budget w ∨ (105 ≤ budget w ∧ budget w ≤ 115)) ∨
    (61 ≤ budget w ∧ ∃ i, entry i = (request (budget w),target (budget w)) ∧
      Middle.afterCount i = false)

theorem covered_counts {w : Word} (h : lo w ≤ 14 ∨ (52 ≤ lo w ∧ lo w ≤ 56) ∨ 62 ≤ lo w) : CoveredCount w := by
  rcases h with tiny|big
  · exact Or.inl (by have := budget_le w; unfold cap at this; split at this <;> omega)
  right
  left
  unfold budget special cap
  split_ifs <;> omega

theorem Plans.WithMass.counted_competes {p : Plans} (a : p.WithMass)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredCount w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  by_cases z : CoveredPriority w
  · exact a.toWithBlocks.toWithBoth.toWithPriority.competes sm w z g
  have top : budget w < 261 := lt_of_not_ge fun u => z (Or.inr (Or.inl u))
  rcases h with tiny|high|⟨mid,i,eq,ok⟩
  · exact (z (Or.inl tiny)).elim
  · obtain ⟨i,eq⟩ := finite_cover (show 61 ≤ budget w by omega) (by omega)
    have ok := SquareFold.Middle.counted_target (i := i) (by rw [eq]; dsimp only [target]; omega)
    exact payment_suffices (by omega) (by omega) eq (a.counted_earned ok) g
  exact payment_suffices mid (by omega) eq (a.counted_earned ok) g

theorem counted_words :
    ∃ p : Plans, p.WithMass ∧ ∀ w, CoveredCount w →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        ∀ q, legal w q → 69 * contacts w q ≤ 200 * contacts w f.pos := by
  obtain ⟨base,draw,restore,peak,extra,more,g⟩ := mass_exists
  let p := regroup (Circle.interval Circle.Search.pick) base draw restore (combine peak (combine extra (combine more base)))
  have a : p.WithMass := g _ _
  refine ⟨p,a,fun w h => ⟨Binary.normalized (p.run w),Binary.roundtrip _,walk_ok _,?_⟩⟩
  intro q legalQ
  rw [contacts_score,Binary.preserves]
  change 69 * contacts w (asFold q legalQ).pos ≤ _
  rw [contacts_score]
  exact a.counted_competes rfl w h (asFold q legalQ)

theorem counted_parities :
    ∃ p : Plans, p.WithMass ∧ ∀ w, (lo w ≤ 14 ∨ (52 ≤ lo w ∧ lo w ≤ 56) ∨ 62 ≤ lo w) →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        (69 * optimum w + 199) / 200 ≤ contacts w f.pos := by
  obtain ⟨p,a,b⟩ := counted_words
  refine ⟨p,a,fun w h => ?_⟩
  obtain ⟨f,e,l,k⟩ := b w (covered_counts h)
  let g := (best_exists w).choose
  have z := k g.pos (walk_ok g)
  rw [contacts_score] at z
  change 69 * optimum w ≤ _ at z
  exact ⟨f,e,l,by omega⟩

end SquareFold
