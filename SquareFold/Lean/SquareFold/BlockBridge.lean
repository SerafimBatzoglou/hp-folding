module

public import SquareFold.CurveBridge
public import SquareFold.BlockCases

/-! Supply the Y cap on actual words and certify the four new requests.
All earlier payments survive the addition of the block trial. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle

def afterBlocks (i : Fin 292) :=
  afterCurve i && decide (i ≠ 24 ∧ i ≠ 31 ∧ i ≠ 32 ∧ i ≠ 39)

theorem blocks_list :
    ((List.finRange 292).filter afterBlocks).map Fin.val =
      List.range 24 ++ [25,29,30,290,291] :=
  by decide +kernel

theorem afterBlocks_count :
    ((List.finRange 292).filter afterBlocks).length = 29 ∧
    ((List.finRange 292).filter fun i => !afterBlocks i).length = 263 := by decide +kernel

theorem blocks_cut : (List.finRange 292).all (fun i =>
    !afterBlocks i || decide ((entry i).2 ≤ 52)) = true := by decide +kernel

theorem blocks_target {i : Fin 292} (big : 53 ≤ (entry i).2) : afterBlocks i = false := by
  have h := List.all_eq_true.mp blocks_cut i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact h.resolve_right (by omega)

end Middle

def BlockSearch (p : Candidate) : Prop :=
  ∀ w c rev, BlockPrice rev (arms w c).1 (arms w c).2 (score c (p w c))

theorem blocks_search : ∃ p : Candidate, BlockSearch p :=
  ⟨fun w c => (blocks_witness w c).choose,fun w c => (blocks_witness w c).choose_spec⟩

namespace Plans
structure WithBlocks (p : Plans) : Prop extends WithBoth p where
  blocks : BlockSearch p.middle

variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithBlocks.extra_paid (a : p.WithBlocks)
    {reject : SquareFold.Middle.ChargeTest}
    (sound : SquareFold.Middle.WithSolo (entry i).2 reject)
    (ok : SquareFold.Middle.Scan.both (SquareFold.Middle.chargeTest reject) i = true)
    (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.Scan.chosen fit pop ok
  have bound := comp.ready_score (Or.inr ⟨sound,a.blocks w _⟩)
    (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.priority w _) (a.both w _) (a.actual w _) (a.prior w _) test
  unfold score at bound
  omega

theorem WithBlocks.blocks_paid (a : p.WithBlocks)
    (ok : SquareFold.Middle.blockTest i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) :=
  a.extra_paid (SquareFold.Middle.WithBlock.solo (SquareFold.Middle.block_sound _)) ok fit

theorem WithBlocks.blocks_earned (a : p.WithBlocks)
    (ok : SquareFold.Middle.afterBlocks i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterCurve i with
  | false => exact a.toWithBoth.curve_earned e fit
  | true =>
    apply a.blocks_paid _ fit
    have h : i = 24 ∨ i = 31 ∨ i = 32 ∨ i = 39 := by
      simp [SquareFold.Middle.afterBlocks,e] at ok
      tauto
    rcases h with rfl|rfl|rfl|rfl
    · exact SquareFold.Middle.block24
    · exact SquareFold.Middle.block31
    · exact SquareFold.Middle.block32
    exact SquareFold.Middle.block39

def AfterBlocks (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterBlocks i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithBlocks.blocks_finish (a : p.WithBlocks) (r : p.AfterBlocks) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterBlocks i with
  | false => exact a.blocks_earned e fit
  | true => exact r i e w fit g

end Plans

theorem blocks_exists :
    ∃ base draw restore peak extra : Candidate, ∀ (interval : (w : Word) → Fold w) (other : Candidate),
      (regroup interval base draw restore (combine peak (combine extra other))).WithBlocks := by
  obtain ⟨base,draw,restore,peak,g⟩ := both_exists
  obtain ⟨extra,e⟩ := blocks_search
  refine ⟨base,draw,restore,peak,extra,fun i o => ⟨g i _,?_⟩⟩
  intro w c rev
  apply (e w c rev).raise
  change score c (extra w c) ≤
    score c (combine base (combine draw (combine restore (combine peak (combine extra o)))) w c)
  unfold combine
  rw [select_score,select_score,select_score,select_score,select_score]
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
    (le_max_of_le_right (le_max_left _ _))))

theorem blocks_plans :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterBlocks i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,extra,g⟩ := blocks_exists
  have a := g line base
  exact ⟨_,a.toWithBoth.toWithPriority.toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.blocks_earned n b⟩

def CoveredBlocks (w : Word) : Prop :=
  budget w ≤ 31 ∨ 151 ≤ budget w ∨
    (61 ≤ budget w ∧ ∃ i, entry i = (request (budget w),target (budget w)) ∧
      Middle.afterBlocks i = false)

theorem covered_75 {w : Word} (h : lo w ≤ 14 ∨ 75 ≤ lo w) : CoveredBlocks w := by
  rcases h with tiny|big
  · exact Or.inl (by have := budget_le w; unfold cap at this; split at this <;> omega)
  right
  left
  unfold budget special cap
  split_ifs <;> omega

theorem Plans.WithBlocks.blocks_competes {p : Plans} (a : p.WithBlocks)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredBlocks w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  by_cases z : CoveredPriority w
  · exact a.toWithBoth.toWithPriority.competes sm w z g
  have top : budget w < 261 := lt_of_not_ge fun u => z (Or.inr (Or.inl u))
  rcases h with tiny|high|⟨mid,i,eq,ok⟩
  · exact (z (Or.inl tiny)).elim
  · obtain ⟨i,eq⟩ := finite_cover (show 61 ≤ budget w by omega) (by omega)
    have ok := SquareFold.Middle.blocks_target (i := i) (by rw [eq]; dsimp only [target]; omega)
    exact payment_suffices (by omega) (by omega) eq (a.blocks_earned ok) g
  exact payment_suffices mid (by omega) eq (a.blocks_earned ok) g

theorem blocks_words :
    ∃ p : Plans, p.WithBlocks ∧ ∀ w, CoveredBlocks w →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        ∀ q, legal w q → 69 * contacts w q ≤ 200 * contacts w f.pos := by
  obtain ⟨base,draw,restore,peak,extra,g⟩ := blocks_exists
  let p := regroup (Circle.interval Circle.Search.pick) base draw restore (combine peak (combine extra base))
  have a : p.WithBlocks := g _ _
  refine ⟨p,a,fun w h => ⟨Binary.normalized (p.run w),Binary.roundtrip _,walk_ok _,?_⟩⟩
  intro q legalQ
  rw [contacts_score,Binary.preserves]
  change 69 * contacts w (asFold q legalQ).pos ≤ _
  rw [contacts_score]
  exact a.blocks_competes rfl w h (asFold q legalQ)

theorem blocks_parities :
    ∃ p : Plans, p.WithBlocks ∧ ∀ w, (lo w ≤ 14 ∨ 75 ≤ lo w) →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        (69 * optimum w + 199) / 200 ≤ contacts w f.pos := by
  obtain ⟨p,a,b⟩ := blocks_words
  refine ⟨p,a,fun w h => ?_⟩
  obtain ⟨f,e,l,k⟩ := b w (covered_75 h)
  let g := (best_exists w).choose
  have z := k g.pos (walk_ok g)
  rw [contacts_score] at z
  change 69 * optimum w ≤ _ at z
  exact ⟨f,e,l,by omega⟩

end SquareFold
