module

public import SquareFold.MixedGroups
public import SquareFold.MixedExtension
public import SquareFold.MixedGap20A27K14Z8
public import SquareFold.MixedGap18A28K13Z8
public import SquareFold.MixedGap16A28K12Z6

/-! The three small-partner tests used by the mixed scan. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP Middle Mixed

theorem opposite : Opposite := by
  intro w s t rev W F sides d low target lower
  unfold yEx
  apply decide_eq_false
  intro hit
  have bound {n a k L : ℕ} := Mixed.population (n := n) (a := a) (k := k) (L := L)
    sides d Finset.subset_union_left Finset.subset_union_right low
  rcases hit with h|h|h
  · have := bound (by constructor <;> omega) stop20_27_14_8 (by omega) (by intro; omega)
    omega
  · have := bound (by constructor <;> omega) gaps18_28_13_8.1 (by omega) (fun _ => gaps18_28_13_8)
    omega
  have := bound (by constructor <;> omega) gaps16_28_12_6.1 (by omega) (fun _ => gaps16_28_12_6)
  omega

end SquareFold.Units
