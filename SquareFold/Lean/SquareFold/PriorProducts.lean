module

public import SquareFold.PriorLedger

/-! Bound cap payments on the full product of the two independent
unit inventories. Every ordinary X unit can use both of its sites. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment SquareFold.Units

def bothSites (S : Finset ℤ) (x : ℤ) (f : ℤ → ℤ) :=
  f x + if x-2 ∈ pairs S then f (x-2) else 0

theorem both_sum (S : Finset ℤ) (f : ℤ → ℤ) :
    ∑ x ∈ tips S, bothSites S x f = ∑ x ∈ S, f x := by
  have p : pairs S ⊆ S := fun _ h => SquareFold.Units.start h
  unfold bothSites
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_sdiff (f := f) p]
  apply congrArg (fun z => (∑ x ∈ tips S, f x)+z)
  apply Finset.sum_bij (fun x _ => x-2)
  · exact fun _ h => (Finset.mem_filter.mp h).2
  · intro a _ b _ h
    omega
  · intro y h
    exact ⟨y+2,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨finish h,apart h⟩,
      by rw [show y+2-2=y by omega]; exact h⟩,by omega⟩
  exact fun _ _ => rfl

def unitEdges (S T : Finset ℤ) (x y : ℤ) :=
  bothSites S x fun z => incidence z y (single T y)

def wholeCost (S T : Finset ℤ) (a b : Cell ℤ ℤ) :=
  zeroOpt (unitEdges S T a.slot.center) b.slot.partner

theorem ordinary_nonneg (S T : Finset ℤ) (a b : Cell ℤ ℤ) : 0 ≤ wholeCost S T a b := by
  unfold wholeCost
  cases b.slot.partner with
  | none => exact le_rfl
  | some y =>
    change 0 ≤ unitEdges S T a.slot.center y
    unfold unitEdges bothSites
    exact add_nonneg (incidence_nonneg _ _ _) (by split; exact incidence_nonneg _ _ _; exact le_rfl)

theorem center_perm (R : Reading ℤ ℤ) :
    (R.cells.map (Slot.center ∘ Cell.slot)).Perm (xs R.order) := by
  rw [← List.map_map,R.slots]
  exact (rows R.positive).1.perm.symm

theorem partner_perm (R : Reading ℤ ℤ) :
    (R.cells.filterMap (Slot.partner ∘ Cell.slot)).Perm (ys R.order) := by
  rw [← List.filterMap_map,R.slots]
  exact (rows R.positive).2.perm.symm

theorem ordinary_product (R U : Reading ℤ ℤ) (S T : Finset ℤ) :
    cross R.cells U.cells (wholeCost S T) = cross (xs R.order) (ys U.order) (unitEdges S T) := by
  rw [← cross_perm (center_perm R) (partner_perm U)]
  simp only [cross,sum_some]
  simp only [tally,List.map_map,Function.comp_def]
  rfl

variable {w : Word} {A B : Finset (Idx w)} (d : Disjoint A B) (h : units B < units A)

include d in
theorem apart_tips (rev : Bool) : Disjoint (tips (X rev A)) (tips (X rev B)) := by
  have e := Alignment.disjoint (chosen_disjoint d rev) rev
  rwa [chosen_fix,chosen_coords] at e

theorem ordinary_sum (rev : Bool) :
    cross (reading d h rev).cells (reading d h (!rev)).cells
      (wholeCost (X rev A) (X (!rev) B)) = ((edges A B).card:ℤ) := by
  rw [ordinary_product,tip_order,tip_order]
  obtain ⟨a,b,_,_⟩ := inventories (apart_tips d rev)
  obtain ⟨_,_,c,e⟩ := inventories (apart_tips d (!rev))
  simp only [cross,tally,← List.sum_toFinset _ a,← List.sum_toFinset _ c,b,e]
  rw [Finset.sum_comm,← all_edges rev,Finset.sum_comm (s := X rev A)]
  exact Finset.sum_congr rfl fun _ _ => both_sum _ _

end SquareFold.Prior
