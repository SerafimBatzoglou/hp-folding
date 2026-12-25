module

public import SquareFold.FreeProduct
public import SquareFold.GapRuns

/-! The unrounded posted price is already paid by the physical
insertion trials. Take both readings, allowing a different bin
partition in each. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP Large Cuts

variable {w : Word} {s t : Finset (Idx w)} {v : ℤ} {rev : Bool}

theorem posted_price (p : ℤ × ℤ) (hp : p ∈ grid rev s t) :
    net rev s t (Bonus.actual (X rev s) (Y rev t)) p ≤ tableBase rev s t true p := by
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  obtain ⟨x,y⟩ := p
  change y ∈ reflect (-1) (heads (Y rev t)) at hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
  have h := basic_bound hx hz
  simp only [net,price,massA,massB,touches_eq,tableBase,Bonus.actual,sub_sub_cancel,↓reduceIte]
  exact add_le_add h le_rfl

def plusCost (s t : Finset (Idx w)) (rev : Bool) :=
  cost s t rev + Bonus.supplement (X rev s) (Y rev t)

theorem posted_bill (d : Disjoint s t) (h : runPrice rev s t v true) :
    plusCost s t rev + 2*(runPairs (lengthsX rev s t) (lengthsY rev s t):ℤ)
      - ((lengthsX rev s t).length:ℤ)*(lengthsY rev s t).length ≤ K s t v := by
  have paid : perCut rev s t v (-1) (Bonus.actual (X rev s) (Y rev t)) := by
    intro k hk
    apply le_trans _ (h k hk)
    unfold bill
    exact add_le_add (Finset.sum_le_sum
      (fun p hp => posted_price p (Finset.mem_filter.mp hp).1)) le_rfl
  have a := price_bound _ _ _ d paid
  have b : plusCost s t rev ≤ ∑ p ∈ grid rev s t, Bonus.actual (X rev s) (Y rev t) p :=
    Bonus.supplemented (apart_arms _ _ _ d)
  linarith only [a,b]

theorem posted_cancel (d : Disjoint s t) (h : ∀ m, runPrice rev s t v m) :
    2*plusCost s t rev + 6*(runPairs (lengthsX rev s t) (lengthsY rev s t):ℤ) ≤
      3*K s t v := by
  have a := price_bound _ _ _ d (cut_le _ _ _ false (h false))
  change (∑ _ ∈ grid rev s t, (0:ℤ)) + _ + 2*_ * _ ≤ _ at a
  rw [Finset.sum_const_zero] at a
  linarith only [a,posted_bill d (h true)]

def ReadBoth (s t : Finset (Idx w)) (v : ℤ) := ∀ r m, runPrice r s t v m

theorem reading_witness (w : Word) (c : ℕ) :
    ∃ f : Fold w, ReadBoth (arms w c).1 (arms w c).2 (score c f) := by
  have p (r : Bool) := Sites.subset_witness (w := w) (c := c) r
    (Finset.Subset.refl _) (Finset.Subset.refl _)
  obtain ⟨f,e⟩ := p false
  obtain ⟨g,h⟩ := p true
  refine ⟨selectFold c f g,?_⟩
  intro r m
  rw [select_score]
  cases r
  · exact (e m).raise (le_max_left _ _)
  exact (h m).raise (le_max_right _ _)

end SquareFold.Units
