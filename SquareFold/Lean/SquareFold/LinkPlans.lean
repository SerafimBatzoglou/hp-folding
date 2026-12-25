module

public import SquareFold.ShiftCases

/-! Combine the four new families of witnesses into the same search. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

structure LinkSearch (p : Candidate) : Prop where
  smallRanks : ∀ w c, Swing.SmallRanksPrices (arms w c).1 (arms w c).2 (score c (p w c))
  paired : ∀ w c, Swing.PairPrices (arms w c).1 (arms w c).2 (score c (p w c))
  three : ∀ w c, Swing.TriplePrices (arms w c).1 (arms w c).2 (score c (p w c))
  six : ∀ w c, SixPrices (arms w c).1 (arms w c).2 (score c (p w c))

theorem LinkSearch.raise {p q : Candidate} (a : LinkSearch p)
    (h : ∀ w c, score c (p w c) ≤ score c (q w c)) : LinkSearch q :=
  ⟨fun w c r => (a.smallRanks w c r).raise (h w c),fun w c r => (a.paired w c r).raise (h w c),
   fun w c r => (a.three w c r).raise (h w c),fun w c r => (a.six w c r).raise (h w c)⟩

theorem link_search : ∃ p : Candidate, LinkSearch p := by
  let r : Candidate := fun w c => (Swing.small_rank_witness w c).choose
  let f : Candidate := fun w c => (Swing.pair_witness w c).choose
  let t : Candidate := fun w c => (Swing.triple_witness w c).choose
  let s : Candidate := fun w c => (six_witness w c).choose
  refine ⟨combine (combine r f) (combine t s),?_⟩
  constructor <;> intro w c rev <;> simp only [combine,select_score]
  · exact ((Swing.small_rank_witness w c).choose_spec rev).raise
      ((le_max_left _ _).trans (le_max_left _ _))
  · exact ((Swing.pair_witness w c).choose_spec rev).raise
      ((le_max_right _ _).trans (le_max_left _ _))
  · exact ((Swing.triple_witness w c).choose_spec rev).raise
      ((le_max_left _ _).trans (le_max_right _ _))
  exact ((six_witness w c).choose_spec rev).raise
    ((le_max_right _ _).trans (le_max_right _ _))

namespace Plans
structure WithLinks (p : Plans) : Prop extends WithReturns p where
  links : LinkSearch p.middle
end Plans

private theorem take_other {w : Word} {c : ℕ} {a b : Candidate} {z : ℤ}
    (h : z ≤ score c (b w c)) : z ≤ score c (combine a b w c) := by
  rw [combine,select_score]
  exact le_max_of_le_right h

private theorem take_first (w : Word) (c : ℕ) (a b : Candidate) :
    score c (a w c) ≤ score c (combine a b w c) := by
  rw [combine,select_score]
  exact le_max_left _ _

theorem link_exists :
    ∃ base draw restore peak extra more pair window half four five six : Candidate,
      ∀ (interval : (w : Word) → Fold w) (other : Candidate),
      (regroup interval base draw restore (combine peak (combine extra (combine more (combine pair
        (combine window (combine half (combine four (combine five (combine six other)))))))))).WithLinks := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,g⟩ := return_exists
  obtain ⟨six,e⟩ := link_search
  refine ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,six,fun i o => ⟨g i _,e.raise ?_⟩⟩
  intro w c
  change score c (six w c) ≤
    score c (combine base (combine draw (combine restore (combine peak (combine extra (combine more
      (combine pair (combine window (combine half (combine four (combine five (combine six o))))))))))) w c)
  iterate 11 apply take_other
  exact take_first w c six o

end SquareFold
