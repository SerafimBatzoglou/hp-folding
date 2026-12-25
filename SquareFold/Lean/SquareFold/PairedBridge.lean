module

public import SquareFold.PairedScore
public import SquareFold.PairedTable
public import SquareFold.UnequalBridge

/-! Apply the strengthened run bound to the same plans. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle

theorem Scan.chosen {w : Word} {i : Fin 292} {N L : ℤ} {test : Filters.Test}
    (fit : (entry i).1 ≤ cap w) (pop : Populations w (entry i).1 N L)
    (ok : Scan.both test i = true) :
    Scan.checked test (((entry i).1-1:ℕ)/2:ℕ) N L (2*((entry i).2:ℤ)-1) = true := by
  have bounds := entry_bounds i
  have sizes' := sizes fit
  simp only [Populations,sizes'.1,sizes'.2] at pop
  have cast : (↑(((entry i).1-1)/2:ℕ) : ℤ) = ((entry i).1-1:ℤ)/2 := by omega
  have cast' : (↑((entry i).1/2:ℕ) : ℤ) = ((entry i).1:ℤ)/2 := by omega
  simp only [Scan.both,Bool.and_eq_true] at ok
  rcases pop with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [cast,cast']
    exact ok.1
  rw [cast,cast']
  exact ok.2

theorem paired_cut : (List.finRange 292).all (fun i =>
    !afterPaired i || decide ((entry i).2 ≤ 63)) = true := by decide +kernel

theorem paired_target {i : Fin 292} (big : 64 ≤ (entry i).2) : afterPaired i = false := by
  have h := List.all_eq_true.mp paired_cut i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact h.resolve_right (by omega)

end Middle


namespace Plans

variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithBoth.paired_paid (a : p.WithBoth)
    (ok : SquareFold.Middle.pairedIndex i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.Scan.chosen fit pop (SquareFold.Middle.paired_checked ok)
  have bound := comp.paired_score (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.priority w _) (a.both w _) (a.actual w _) (a.prior w _) test
  unfold score at bound
  omega

theorem WithBoth.paired_earned (a : p.WithBoth)
    (ok : SquareFold.Middle.afterPaired i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterUnequal i with
  | false => exact a.unequal_earned e fit
  | true =>
    apply a.paired_paid _ fit
    simpa [SquareFold.Middle.afterPaired,e] using ok

def AfterPaired (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterPaired i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithBoth.paired_finish (a : p.WithBoth) (r : p.AfterPaired) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterPaired i with
  | false => exact a.paired_earned e fit
  | true => exact r i e w fit g

end Plans

theorem paired_plans :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterPaired i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,g⟩ := both_exists
  have a := g line base
  exact ⟨_,a.toWithPriority.toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.paired_earned n b⟩

def CoveredPaired (w : Word) : Prop :=
  budget w ≤ 31 ∨ 183 ≤ budget w ∨
    (61 ≤ budget w ∧ ∃ i, entry i = (request (budget w),target (budget w)) ∧
      Middle.afterPaired i = false)

theorem covered_91 {w : Word} (h : lo w ≤ 14 ∨ 91 ≤ lo w) : CoveredPaired w := by
  rcases h with tiny|big
  · exact Or.inl (by have := budget_le w; unfold cap at this; split at this <;> omega)
  right
  left
  unfold budget special cap
  split_ifs <;> omega

theorem covered_104 {w : Word} (h : lo w ≤ 14 ∨ 104 ≤ lo w) : CoveredPaired w :=
  covered_91 (by omega)

theorem Plans.WithBoth.paired_competes {p : Plans} (a : p.WithBoth)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredPaired w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  by_cases z : CoveredPriority w
  · exact a.toWithPriority.competes sm w z g
  have top : budget w < 261 := lt_of_not_ge fun u => z (Or.inr (Or.inl u))
  rcases h with tiny|high|⟨mid,i,eq,ok⟩
  · exact (z (Or.inl tiny)).elim
  · obtain ⟨i,eq⟩ := finite_cover (show 61 ≤ budget w by omega) (by omega)
    have ok := SquareFold.Middle.paired_target (i := i) (by rw [eq]; dsimp only [target]; omega)
    exact payment_suffices (by omega) (by omega) eq (a.paired_earned ok) g
  exact payment_suffices mid (by omega) eq (a.paired_earned ok) g

theorem paired_words :
    ∃ p : Plans, p.WithBoth ∧ ∀ w, CoveredPaired w →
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
  exact a.paired_competes rfl w h (asFold q legalQ)

theorem paired_parities :
    ∃ p : Plans, p.WithBoth ∧ ∀ w, (lo w ≤ 14 ∨ 91 ≤ lo w) →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        (69 * optimum w + 199) / 200 ≤ contacts w f.pos := by
  obtain ⟨p,a,b⟩ := paired_words
  refine ⟨p,a,fun w h => ?_⟩
  obtain ⟨f,e,l,k⟩ := b w (covered_91 h)
  let g := (best_exists w).choose
  have z := k g.pos (walk_ok g)
  rw [contacts_score] at z
  change 69 * optimum w ≤ _ at z
  exact ⟨f,e,l,by omega⟩

end SquareFold
