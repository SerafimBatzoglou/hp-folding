module

public import SquareFold.MassBridge
public import SquareFold.Sparse17
public import SquareFold.Sparse18
public import SquareFold.Sparse22
public import SquareFold.Sparse23

/-! Add four requests without extending the search family. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle

def afterSparse (i : Fin 292) :=
  afterMass i && decide (i ≠ 17 ∧ i ≠ 18 ∧ i ≠ 22 ∧ i ≠ 23)

theorem sparse_list :
    ((List.finRange 292).filter afterSparse).map Fin.val =
      List.range 17 ++ [19,20,21,290,291] := by decide +kernel

theorem afterSparse_count :
    ((List.finRange 292).filter afterSparse).length = 22 ∧
    ((List.finRange 292).filter fun i => !afterSparse i).length = 270 := by decide +kernel

theorem sparse_cut : (List.finRange 292).all (fun i =>
    !afterSparse i || decide ((entry i).2 ≤ 43)) = true := by decide +kernel

theorem sparse_target {i : Fin 292} (big : 44 ≤ (entry i).2) : afterSparse i = false := by
  have h := List.all_eq_true.mp sparse_cut i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact h.resolve_right (by omega)

end Middle

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithMass.sparse_paid (a : p.WithMass)
    (ok : SquareFold.Middle.Sparse.test i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.Scan.chosen fit pop ok
  have bound := comp.sparse_score ⟨a.mass w _,a.blocks w _⟩
    (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.priority w _) (a.both w _) (a.actual w _) (a.prior w _) test
  unfold score at bound
  omega

theorem WithMass.sparse_earned (a : p.WithMass)
    (ok : SquareFold.Middle.afterSparse i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterMass i with
  | false => exact a.mass_earned e fit
  | true =>
    apply a.sparse_paid _ fit
    have h : i = 17 ∨ i = 18 ∨ i = 22 ∨ i = 23 := by
      simp [SquareFold.Middle.afterSparse,e] at ok
      tauto
    rcases h with rfl|rfl|rfl|rfl
    · exact SquareFold.Middle.Sparse.case17
    · exact SquareFold.Middle.Sparse.case18
    · exact SquareFold.Middle.Sparse.case22
    exact SquareFold.Middle.Sparse.case23

def AfterSparse (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterSparse i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithMass.sparse_finish (a : p.WithMass) (r : p.AfterSparse) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterSparse i with
  | false => exact a.sparse_earned e fit
  | true => exact r i e w fit g

end Plans

theorem sparse_plans :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterSparse i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,extra,more,g⟩ := mass_exists
  have a := g line base
  exact ⟨_,a.toWithBlocks.toWithBoth.toWithPriority.toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.sparse_earned n b⟩

def CoveredSparse (w : Word) : Prop :=
  budget w ≤ 31 ∨ 125 ≤ budget w ∨
    (61 ≤ budget w ∧ ∃ i, entry i = (request (budget w),target (budget w)) ∧
      Middle.afterSparse i = false)

theorem covered_62 {w : Word} (h : lo w ≤ 14 ∨ 62 ≤ lo w) : CoveredSparse w := by
  rcases h with tiny|big
  · exact Or.inl (by have := budget_le w; unfold cap at this; split at this <;> omega)
  right
  left
  unfold budget special cap
  split_ifs <;> omega

theorem Plans.WithMass.sparse_competes {p : Plans} (a : p.WithMass)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredSparse w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  by_cases z : CoveredPriority w
  · exact a.toWithBlocks.toWithBoth.toWithPriority.competes sm w z g
  have top : budget w < 261 := lt_of_not_ge fun u => z (Or.inr (Or.inl u))
  rcases h with tiny|high|⟨mid,i,eq,ok⟩
  · exact (z (Or.inl tiny)).elim
  · obtain ⟨i,eq⟩ := finite_cover (show 61 ≤ budget w by omega) (by omega)
    have ok := SquareFold.Middle.sparse_target (i := i) (by rw [eq]; dsimp only [target]; omega)
    exact payment_suffices (by omega) (by omega) eq (a.sparse_earned ok) g
  exact payment_suffices mid (by omega) eq (a.sparse_earned ok) g

theorem sparse_words :
    ∃ p : Plans, p.WithMass ∧ ∀ w, CoveredSparse w →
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
  exact a.sparse_competes rfl w h (asFold q legalQ)

theorem sparse_parities :
    ∃ p : Plans, p.WithMass ∧ ∀ w, (lo w ≤ 14 ∨ 62 ≤ lo w) →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        (69 * optimum w + 199) / 200 ≤ contacts w f.pos := by
  obtain ⟨p,a,b⟩ := sparse_words
  refine ⟨p,a,fun w h => ?_⟩
  obtain ⟨f,e,l,k⟩ := b w (covered_62 h)
  let g := (best_exists w).choose
  have z := k g.pos (walk_ok g)
  rw [contacts_score] at z
  change 69 * optimum w ≤ _ at z
  exact ⟨f,e,l,by omega⟩

end SquareFold
