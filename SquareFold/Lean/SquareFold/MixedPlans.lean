module

public import SquareFold.MixedWinner
public import SquareFold.SharedExtension
public import SquareFold.TightPlans

/-! Include both the close-turn and mixed constructions at the
last two requests, in both directions of reading. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Units
def MixedPrices {w : Word} (s t : Finset (Idx w)) (z : ℤ) : Prop :=
  ∀ rev W, z < W → Mixed.Low (Sites.board rev (s ∪ t)) W

theorem mixed_witness (w : Word) (c : ℕ) :
    ∃ f : Fold w, SharedPrices (arms w c).1 (arms w c).2 (score c f) ∧
      MixedPrices (arms w c).1 (arms w c).2 (score c f) := by
  have un : (arms w c).1 ∪ (arms w c).2 = selected w c := by
    unfold arms selected
    dsimp only
    split
    · rfl
    exact Finset.union_comm _ _
  have each (rev : Bool) :
      ∃ f : Fold w, ∀ W, score c f < W → Mixed.Low (Sites.board rev (selected w c)) W := by
    obtain ⟨f,h⟩ := Mixed.witness (Sites.board rev (selected w c))
    refine ⟨Drawing.restoreWalk rev f,fun W low => h W ?_⟩
    unfold score at low
    rw [Drawing.restore_paid] at low
    change (paid f (Drawing.readSites rev (selected w c)):ℤ) < W
    omega
  obtain ⟨f,h⟩ := each false
  obtain ⟨g,k⟩ := each true
  obtain ⟨u,p⟩ := shared_witness w c
  refine ⟨selectFold c u (selectFold c f g),?_⟩
  rw [select_score,select_score]
  refine ⟨fun rev low => p rev (by omega),fun rev W low => ?_⟩
  rw [un]
  cases rev
  · exact h W (by omega)
  exact k W (by omega)

end Units

namespace Plans
structure WithMixed (p : Plans) : Prop extends WithTightTurns p where
  mixed : ∀ w c, SharedPrices (arms w c).1 (arms w c).2 (score c (p.middle w c)) ∧
    MixedPrices (arms w c).1 (arms w c).2 (score c (p.middle w c))
end Plans

private theorem take_other {w : Word} {c : ℕ} {a b : Candidate} {z : ℤ}
    (h : z ≤ score c (b w c)) : z ≤ score c (combine a b w c) := by
  rw [combine,select_score]
  exact le_max_of_le_right h

private theorem take_first (w : Word) (c : ℕ) (a b : Candidate) :
    score c (a w c) ≤ score c (combine a b w c) := by
  rw [combine,select_score]
  exact le_max_left _ _

theorem mixed_exists :
    ∃ base draw restore peak extra more pair window half four five six seven eight nine ten eleven twelve : Candidate,
      ∀ (interval : (w : Word) → Fold w) (other : Candidate),
      (regroup interval base draw restore (combine peak (combine extra (combine more (combine pair
        (combine window (combine half (combine four (combine five (combine six (combine seven (combine eight (combine nine (combine ten (combine eleven (combine twelve other)))))))))))))))).WithMixed := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,six,seven,eight,nine,ten,eleven,g⟩ := tight_turn_exists
  let twelve : Candidate := fun w c => (mixed_witness w c).choose
  refine ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,six,seven,eight,nine,ten,eleven,twelve,fun i o => ⟨g i _,?_⟩⟩
  intro w c
  have le : score c (twelve w c) ≤
    score c (combine base (combine draw (combine restore (combine peak (combine extra (combine more
      (combine pair (combine window (combine half (combine four (combine five (combine six (combine seven (combine eight (combine nine (combine ten (combine eleven (combine twelve o))))))))))))))))) w c) := by
    iterate 17 apply take_other
    exact take_first w c twelve o
  obtain ⟨a,b⟩ := (mixed_witness w c).choose_spec
  exact ⟨fun rev low => a rev (lt_of_le_of_lt le low),
    fun rev W low => b rev W (lt_of_le_of_lt le low)⟩

end SquareFold
