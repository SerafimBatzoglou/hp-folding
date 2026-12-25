module

public import CubicHP.StackExpanderPort

/-! Identify the original order isomorphism by counting earlier positions in the same fiber. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Positions

open Clause Expansion
variable {l m : ℕ} (F : Formula l m) (v : Fin m)

def rank (o : Occ l) := (Finset.univ.filter (fun x =>
  F.var x = v ∧ (Edges.index x).val < (Edges.index o).val)).card

private theorem increasing {X : Type} [LinearOrder X] (s : Finset X) (i j : Fin s.card) :
    (s.orderIsoOfFin rfl i).val < (s.orderIsoOfFin rfl j).val ↔ i < j :=
  (s.orderIsoOfFin rfl).lt_iff_lt

theorem before (i j : Fin (fiber F v).card) :
    (Edges.index (point F v i)).val < (Edges.index (point F v j)).val ↔ i < j := by
  exact @increasing _ (Edges.index (l := l)).linearOrder (fiber F v) i j

theorem rank_point (i : Fin (fiber F v).card) : rank F v (point F v i) = i.val := by
  have h : rank F v (point F v i) = (Finset.Iio i).card := by
    symm
    apply Finset.card_bij (fun j _ => point F v j)
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,owner F v j,
        (before F v j i).mpr (Finset.mem_Iio.mp hj)⟩
    · exact fun _ _ _ _ e => distinct F v e
    · intro y hy
      obtain ⟨_,e,lt⟩ := Finset.mem_filter.mp hy
      obtain ⟨j,rfl⟩ := covered F y e
      exact ⟨j,Finset.mem_Iio.mpr ((before F v j i).mp lt),rfl⟩
  rw [h,Fin.card_Iio]

end CubicHP.Machine.Stack.Positions
