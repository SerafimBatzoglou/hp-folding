module

public import SquareFold.SoloBridge
public import SquareFold.Mass29
public import SquareFold.Mass30

/-! Add the weighted and isolated-double trials to the candidate
family. Retain every old payment by the same pointwise maximum. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle

def afterMass (i : Fin 292) :=
  afterSolo i && decide (i ≠ 29 ∧ i ≠ 30)

theorem mass_list :
    ((List.finRange 292).filter afterMass).map Fin.val =
      List.range 24 ++ [290,291] := by decide +kernel

theorem afterMass_count :
    ((List.finRange 292).filter afterMass).length = 26 ∧
    ((List.finRange 292).filter fun i => !afterMass i).length = 266 := by decide +kernel

theorem mass_cut : (List.finRange 292).all (fun i =>
    !afterMass i || decide ((entry i).2 ≤ 45)) = true := by decide +kernel

theorem mass_target {i : Fin 292} (big : 46 ≤ (entry i).2) : afterMass i = false := by
  have h := List.all_eq_true.mp mass_cut i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact h.resolve_right (by omega)

end Middle

def MassSearch (p : Candidate) : Prop :=
  ∀ w c, MassPrice (arms w c).1 (arms w c).2 (score c (p w c))

theorem mass_search : ∃ p : Candidate, MassSearch p :=
  ⟨fun w c => (mass_witness w c).choose,fun w c => (mass_witness w c).choose_spec⟩

namespace Plans
structure WithMass (p : Plans) : Prop extends WithBlocks p where
  mass : MassSearch p.middle

variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithMass.mass_paid (a : p.WithMass)
    (ok : SquareFold.Middle.Mass.test i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.Scan.chosen fit pop ok
  have bound := comp.mass_score ⟨a.mass w _,a.blocks w _⟩
    (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.priority w _) (a.both w _) (a.actual w _) (a.prior w _) test
  unfold score at bound
  omega

theorem WithMass.mass_earned (a : p.WithMass)
    (ok : SquareFold.Middle.afterMass i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterSolo i with
  | false => exact a.toWithBlocks.solo_earned e fit
  | true =>
    apply a.mass_paid _ fit
    have h : i = 29 ∨ i = 30 := by
      simp [SquareFold.Middle.afterMass,e] at ok
      tauto
    rcases h with rfl|rfl
    · exact SquareFold.Middle.Mass.case29
    exact SquareFold.Middle.Mass.case30

def AfterMass (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterMass i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithMass.mass_finish (a : p.WithMass) (r : p.AfterMass) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterMass i with
  | false => exact a.mass_earned e fit
  | true => exact r i e w fit g

end Plans

theorem mass_exists :
    ∃ base draw restore peak extra more : Candidate,
      ∀ (interval : (w : Word) → Fold w) (other : Candidate),
      (regroup interval base draw restore (combine peak (combine extra (combine more other)))).WithMass := by
  obtain ⟨base,draw,restore,peak,extra,g⟩ := blocks_exists
  obtain ⟨more,e⟩ := mass_search
  refine ⟨base,draw,restore,peak,extra,more,fun i o => ⟨g i _,?_⟩⟩
  intro w c
  apply (e w c).raise
  change score c (more w c) ≤
    score c (combine base (combine draw (combine restore (combine peak (combine extra (combine more o))))) w c)
  unfold combine
  rw [select_score,select_score,select_score,select_score,select_score,select_score]
  omega

theorem mass_plans :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterMass i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,extra,more,g⟩ := mass_exists
  have a := g line base
  exact ⟨_,a.toWithBlocks.toWithBoth.toWithPriority.toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.mass_earned n b⟩

def CoveredMass (w : Word) : Prop :=
  budget w ≤ 31 ∨ 131 ≤ budget w ∨
    (61 ≤ budget w ∧ ∃ i, entry i = (request (budget w),target (budget w)) ∧
      Middle.afterMass i = false)

theorem covered_65 {w : Word} (h : lo w ≤ 14 ∨ 65 ≤ lo w) : CoveredMass w := by
  rcases h with tiny|big
  · exact Or.inl (by have := budget_le w; unfold cap at this; split at this <;> omega)
  right
  left
  unfold budget special cap
  split_ifs <;> omega

theorem Plans.WithMass.mass_competes {p : Plans} (a : p.WithMass)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredMass w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  by_cases z : CoveredPriority w
  · exact a.toWithBlocks.toWithBoth.toWithPriority.competes sm w z g
  have top : budget w < 261 := lt_of_not_ge fun u => z (Or.inr (Or.inl u))
  rcases h with tiny|high|⟨mid,i,eq,ok⟩
  · exact (z (Or.inl tiny)).elim
  · obtain ⟨i,eq⟩ := finite_cover (show 61 ≤ budget w by omega) (by omega)
    have ok := SquareFold.Middle.mass_target (i := i) (by rw [eq]; dsimp only [target]; omega)
    exact payment_suffices (by omega) (by omega) eq (a.mass_earned ok) g
  exact payment_suffices mid (by omega) eq (a.mass_earned ok) g

theorem mass_words :
    ∃ p : Plans, p.WithMass ∧ ∀ w, CoveredMass w →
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
  exact a.mass_competes rfl w h (asFold q legalQ)

theorem mass_parities :
    ∃ p : Plans, p.WithMass ∧ ∀ w, (lo w ≤ 14 ∨ 65 ≤ lo w) →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        (69 * optimum w + 199) / 200 ≤ contacts w f.pos := by
  obtain ⟨p,a,b⟩ := mass_words
  refine ⟨p,a,fun w h => ?_⟩
  obtain ⟨f,e,l,k⟩ := b w (covered_65 h)
  let g := (best_exists w).choose
  have z := k g.pos (walk_ok g)
  rw [contacts_score] at z
  change 69 * optimum w ≤ _ at z
  exact ⟨f,e,l,by omega⟩

end SquareFold
