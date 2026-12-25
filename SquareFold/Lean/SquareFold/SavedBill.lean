module

public import SquareFold.SingleBonus
public import SquareFold.ReturnPrice

/-! Retain singleton credits in both insertion comparisons. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP Large Cuts
open Sites (ReturnPrice improved)
variable {w : Word} {s t : Finset (Idx w)} {v : ℤ} {rev : Bool}

def savedCost (s t : Finset (Idx w)) (rev : Bool) :=
  plusCost s t rev + (Bonus.saved (X rev s) (Y rev t)).card

theorem saved_posted (d : Disjoint s t) (h : runPrice rev s t v true) :
    savedCost s t rev + 2*(runPairs (lengthsX rev s t) (lengthsY rev s t):ℤ)
      - ((lengthsX rev s t).length:ℤ)*(lengthsY rev s t).length ≤ K s t v := by
  have paid : perCut rev s t v (-1) (Bonus.actual (X rev s) (Y rev t)) := by
    intro k hk
    apply le_trans _ (h k hk)
    unfold bill
    exact add_le_add (Finset.sum_le_sum
      (fun p hp => posted_price p (Finset.mem_filter.mp hp).1)) le_rfl
  have a := price_bound _ _ _ d paid
  have b : savedCost s t rev ≤ ∑ p ∈ grid rev s t, Bonus.actual (X rev s) (Y rev t) p :=
    Bonus.saved_total (apart_arms _ _ _ d)
  linarith only [a,b]

theorem saved_return (d : Disjoint s t) (h : ReturnPrice rev s t v) :
    savedCost s t rev + 2*(runPairs (lengthsX rev s t) (lengthsY rev s t):ℤ)
      - (population s t rev-(matrix (X rev s) (Y rev t)).g)*(lengthsY rev s t).length ≤ K s t v := by
  have each : ∀ k ∈ cuts (armA rev s) (armB rev t),
      bill (armA rev s) (armB rev t) (net rev s t (Bonus.actual (X rev s) (Y rev t)))
        (fun p => insertion rev s t 0 p - debit rev s t p) k ≤ 2*v+1 := by
    intro k hk
    apply le_trans _ (h k hk)
    unfold bill
    exact add_le_add (Finset.sum_le_sum
      (fun p hp => posted_price p (Finset.mem_filter.mp hp).1))
      (Finset.sum_le_sum fun p _ => debit_point rev s t p)
  have a := average (apart_arms rev s t d) each
  rw [← grid,net_sum,Finset.sum_sub_distrib,insertion_sum,size,cardA,cardB,zero_mul,zero_mul] at a
  have b : savedCost s t rev ≤ ∑ p ∈ grid rev s t, Bonus.actual (X rev s) (Y rev t) p :=
    Bonus.saved_total (apart_arms _ _ _ d)
  unfold K
  linarith only [a,b,debit_sum rev s t]

theorem saved_min (d : Disjoint s t) (h : ReturnPrice rev s t v) (g : runPrice rev s t v true) :
    savedCost s t rev + 2*(runPairs (lengthsX rev s t) (lengthsY rev s t):ℤ)
      - min ((lengthsX rev s t).length:ℤ) (population s t rev-(matrix (X rev s) (Y rev t)).g) *
        (lengthsY rev s t).length ≤ K s t v := by
  rcases le_total ((lengthsX rev s t).length:ℤ)
      (population s t rev-(matrix (X rev s) (Y rev t)).g) with a|a
  · rw [min_eq_left a]
    exact saved_posted d g
  rw [min_eq_right a]
  exact saved_return d h

end SquareFold.Units
