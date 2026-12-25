module

public import SquareFold.ReturnBill
public import SquareFold.FreeBill
public import SquareFold.RunBudget

/-! A marked Y unit can follow at most one Y gap. The other arm
has Q occupied gaps. Hence we can debit at most Q(q−g) blocks. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP Large Cuts
open Sites (ReturnPrice improved exposed)
variable {w : Word} {s t : Finset (Idx w)} {v v' : ℤ} {rev : Bool}
open scoped Classical

noncomputable def debit (rev : Bool) (s t : Finset (Idx w)) (p : ℤ × ℤ) :=
  (live (outY rev s t p.1) : ℤ) *
    (if p.2 ∈ exposed (X rev s) (Y rev t) then (1:ℤ) else 0)

theorem debit_point (rev : Bool) (s t : Finset (Idx w)) (p : ℤ × ℤ) :
    insertion rev s t 0 p - debit rev s t p ≤ improved (X rev s) (Y rev t) p := by
  unfold improved debit insertion Sites.volume Sites.saving Replay.blockCost
  rw [Sites.poolX,Sites.poolY]
  simp only [zero_mul,add_zero,↓reduceIte,live]
  split_ifs <;> simp_all only [Nat.cast_one,Nat.cast_zero,mul_one,mul_zero] <;> omega

theorem debit_sum (rev : Bool) (s t : Finset (Idx w)) :
    ∑ p ∈ grid rev s t, debit rev s t p ≤
      (population s t rev-(matrix (X rev s) (Y rev t)).g)*(lengthsY rev s t).length := by
  let U := exposed (X rev s) (Y rev t)
  have sub : U ⊆ armB rev t := Finset.filter_subset _ _
  have count : (∑ y ∈ armB rev t, if y ∈ U then (1:ℤ) else 0) = U.card := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub,
        Finset.sum_const,nsmul_eq_mul,mul_one]
  unfold grid debit
  rw [Finset.sum_product]
  simp only [← Finset.mul_sum]
  change (∑ x ∈ armA rev s, (live (outY rev s t x):ℤ) * (∑ y ∈ armB rev t, if y ∈ U then (1:ℤ) else 0)) ≤ _
  simp_rw [count]
  rw [← Finset.sum_mul,← Nat.cast_sum,lengthsY,← bins_length,mul_comm]
  exact mul_le_mul_of_nonneg_right (Sites.exposed_count (X rev s) (Y rev t)) (by omega)

theorem return_bill (d : Disjoint s t) (h : ReturnPrice rev s t v) :
    plusCost s t rev + 2*(runPairs (lengthsX rev s t) (lengthsY rev s t):ℤ)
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
  have b : plusCost s t rev ≤ ∑ p ∈ grid rev s t, Bonus.actual (X rev s) (Y rev t) p :=
    Bonus.supplemented (apart_arms _ _ _ d)
  unfold K
  linarith only [a,b,debit_sum rev s t]

theorem return_min (d : Disjoint s t) (h : ReturnPrice rev s t v) (g : runPrice rev s t v true) :
    plusCost s t rev + 2*(runPairs (lengthsX rev s t) (lengthsY rev s t):ℤ)
      - min ((lengthsX rev s t).length:ℤ) (population s t rev-(matrix (X rev s) (Y rev t)).g) *
        (lengthsY rev s t).length ≤ K s t v := by
  rcases le_total ((lengthsX rev s t).length:ℤ)
      (population s t rev-(matrix (X rev s) (Y rev t)).g) with a|a
  · rw [min_eq_left a]
    exact posted_bill d g
  rw [min_eq_right a]
  exact return_bill d h

def ReturnPrices (s t : Finset (Idx w)) (v : ℤ) := ∀ rev, ReturnPrice rev s t v

theorem return_raise (h : ReturnPrice rev s t v) (le : v ≤ v') : ReturnPrice rev s t v' :=
  fun k m => (h k m).trans (by omega)

theorem return_witness (w : Word) (c : ℕ) :
    ∃ f : Fold w, ReturnPrices (arms w c).1 (arms w c).2 (score c f) := by
  obtain ⟨f,e⟩ := Sites.return_price w c false
  obtain ⟨g,h⟩ := Sites.return_price w c true
  refine ⟨selectFold c f g,?_⟩
  intro r
  rw [select_score]
  cases r
  · exact return_raise e (le_max_left _ _)
  exact return_raise h (le_max_right _ _)

end SquareFold.Units
