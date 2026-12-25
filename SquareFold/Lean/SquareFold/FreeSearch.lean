module

public import SquareFold.FreeCounts
public import SquareFold.DemandBridge

/-! Both partitions can be used without assuming that they agree.
Use the best physical trial and apply the same cap separately. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Units
open Middle Large
variable {w : Word} {s t : Finset (Idx w)} {v u m W M : ℤ}

def CompletePrices (s t : Finset (Idx w)) (v : ℤ) :=
  ReadBoth s t v ∧ ∀ rev, Priority rev s t v

theorem CompletePrices.raise (h : CompletePrices s t u) (e : u ≤ v) :
    CompletePrices s t v :=
  ⟨fun r m => (h.1 r m).raise e,fun r => (h.2 r).raise e⟩

theorem complete_prices (w : Word) (c : ℕ) :
    ∃ f : Fold w, CompletePrices (arms w c).1 (arms w c).2 (score c f) := by
  obtain ⟨f,x⟩ := reading_witness w c
  obtain ⟨g,y⟩ := priority_witness w c false
  obtain ⟨h,z⟩ := priority_witness w c true
  refine ⟨selectFold c f (selectFold c g h),?_⟩
  rw [select_score,select_score]
  refine ⟨fun r m => (x r m).raise (le_max_left _ _),?_⟩
  intro r
  cases r
  · exact y.raise (le_max_of_le_right (le_max_left _ _))
  exact z.raise (le_max_of_le_right (le_max_right _ _))

def floorCost (s t : Finset (Idx w)) (rev : Bool) :=
  cost s t rev + Bonus.floorPrice (X rev s) (Y rev t)

theorem CompletePrices.budget (h : CompletePrices s t v) (d : Disjoint s t)
    (mp : 0 < m) (ms : m ≤ s.card) (mt : m ≤ t.card)
    (low : v < W) (size : W ≤ m) (rev : Bool) :
    let J := j m s.card t.card (2*W-1) (units t) (units s)
    let cap := runCeiling m W (s.card-units s) (t.card-units t)
    let r := m - (edges s t).card + twiceCount s t
    2*floorCost s t rev + 6*max r (3*r-2*cap) ≤
      3*(2*(edges s t).card+2*m-J) := by
  intro J cap r
  have k : K s t v ≤ 2*(edges s t).card+2*m-J := by
    have e := mul_le_mul_of_nonneg_right (show 2*v+1 ≤ 2*W-1 by omega)
      (show 0 ≤ (units s:ℤ)+units t by omega)
    unfold K J j
    linarith only [e]
  have x : r ≤ ((isolated s t).card:ℤ) := by unfold r twiceCount; omega
  have y : r ≤ ((isolated t s).card:ℤ) := by unfold r twiceCount; omega
  have lo : r ≤ m := by
    have := Finset.card_filter_le s (fun i => ¬ ∃ j ∈ t, Along i j)
    unfold r twiceCount isolated
    omega
  have pk : Peaks rev s t cap := (h.2 rev).cap low (size.trans ms) (size.trans mt)
  have extra := pk.depth (r := r) (by omega : cap < cap+1)
    (by unfold cap runCeiling; omega) (by omega) (by omega) x y
  have a := totalX rev s t (by omega)
  have b := totalY rev s t (by omega)
  have e := runs_min (lengthsX rev s t) (lengthsY rev s t)
  have z := posted_cancel d (h.1 rev)
  have small : floorCost s t rev ≤ plusCost s t rev := add_le_add le_rfl (Bonus.floor_le _ _)
  omega

end Units

def BothSearch (p : Candidate) : Prop := ∀ w c,
  CompletePrices (arms w c).1 (arms w c).2 (score c (p w c))

theorem both_search : ∃ p : Candidate, BothSearch p :=
  ⟨fun w c => Classical.choose (complete_prices w c),
    fun w c => Classical.choose_spec (complete_prices w c)⟩

theorem common_both :
    ∃ base draw restore peak : Candidate, ∀ (interval : (w : Word) → Fold w) (other : Candidate),
      let p := regroup interval base draw restore (combine peak other)
      p.WithPriority ∧ BothSearch p.middle := by
  obtain ⟨base,draw,restore,s,t,r,_⟩ := regrouped_exists
  obtain ⟨peak,k⟩ := both_search
  refine ⟨base,draw,restore,peak,fun interval other => ⟨?_,?_⟩⟩
  · exact Plans.withPriority_of_winners s t r (fun w c => (k w c).2 _) _ _
  intro w c
  apply (k w c).raise
  change score c (peak w c) ≤
    score c (combine base (combine draw (combine restore (combine peak other))) w c)
  unfold combine
  rw [select_score,select_score,select_score,select_score]
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))

end SquareFold
