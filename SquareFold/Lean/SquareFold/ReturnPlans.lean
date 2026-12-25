module

public import SquareFold.DualCutCases

/-! Combine the four new families of witnesses into the same search. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

structure ReturnSearch (p : Candidate) : Prop where
  ranks : ∀ w c, Swing.RanksPrices (arms w c).1 (arms w c).2 (score c (p w c))
  free : ∀ w c, Swing.FreePrices (arms w c).1 (arms w c).2 (score c (p w c))
  extra : ∀ w c, ReturnPrices (arms w c).1 (arms w c).2 (score c (p w c))
  shift : ∀ w c, ShiftPrices (arms w c).1 (arms w c).2 (score c (p w c))

theorem ReturnSearch.raise {p q : Candidate} (a : ReturnSearch p)
    (h : ∀ w c, score c (p w c) ≤ score c (q w c)) : ReturnSearch q :=
  ⟨fun w c r => (a.ranks w c r).raise (h w c),fun w c r => (a.free w c r).raise (h w c),
   fun w c r => return_raise (a.extra w c r) (h w c),fun w c r => (a.shift w c r).raise (h w c)⟩

theorem return_search : ∃ p : Candidate, ReturnSearch p := by
  let r : Candidate := fun w c => (Swing.rank_witness w c).choose
  let f : Candidate := fun w c => (Swing.free_witness w c).choose
  let t : Candidate := fun w c => (return_witness w c).choose
  let s : Candidate := fun w c => (shift_witness w c).choose
  refine ⟨combine (combine r f) (combine t s),?_⟩
  constructor <;> intro w c rev <;> simp only [combine,select_score]
  · exact ((Swing.rank_witness w c).choose_spec rev).raise
      ((le_max_left _ _).trans (le_max_left _ _))
  · exact ((Swing.free_witness w c).choose_spec rev).raise
      ((le_max_right _ _).trans (le_max_left _ _))
  · exact return_raise ((return_witness w c).choose_spec rev)
      ((le_max_left _ _).trans (le_max_right _ _))
  exact ((shift_witness w c).choose_spec rev).raise
    ((le_max_right _ _).trans (le_max_right _ _))

namespace Plans
structure WithReturns (p : Plans) : Prop extends WithDualCuts p where
  returned : ReturnSearch p.middle
end Plans

private theorem take_other {w : Word} {c : ℕ} {a b : Candidate} {z : ℤ}
    (h : z ≤ score c (b w c)) : z ≤ score c (combine a b w c) := by
  rw [combine,select_score]
  exact le_max_of_le_right h

private theorem take_first (w : Word) (c : ℕ) (a b : Candidate) :
    score c (a w c) ≤ score c (combine a b w c) := by
  rw [combine,select_score]
  exact le_max_left _ _

theorem return_exists :
    ∃ base draw restore peak extra more pair window half four five : Candidate,
      ∀ (interval : (w : Word) → Fold w) (other : Candidate),
      (regroup interval base draw restore (combine peak (combine extra (combine more (combine pair
        (combine window (combine half (combine four (combine five other))))))))).WithReturns := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,four,g⟩ := dual_cut_exists
  obtain ⟨five,e⟩ := return_search
  refine ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,fun i o => ⟨g i _,e.raise ?_⟩⟩
  intro w c
  change score c (five w c) ≤
    score c (combine base (combine draw (combine restore (combine peak (combine extra (combine more
      (combine pair (combine window (combine half (combine four (combine five o)))))))))) w c)
  iterate 10 apply take_other
  exact take_first w c five o

end SquareFold
