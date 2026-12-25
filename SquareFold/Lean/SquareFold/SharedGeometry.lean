module

public import SquareFold.SharedBins
public import SquareFold.SharedLimits
public import SquareFold.NestedX15A26H8G0
public import SquareFold.NestedX14A26H10G0
public import SquareFold.NestedX14A25H0G6
public import SquareFold.NestedX14A27H7G0
public import SquareFold.NestedX15A27H5G0
public import SquareFold.NestedX15A27H0G4
public import SquareFold.NestedX14A28H0G4
public import SquareFold.NestedX14A27H0G4
public import SquareFold.NestedX15A28H0G3
public import SquareFold.NestedX14A29H0G3

/-! The best available usual limit in each population range. The
absolute cap and the shared budget will both be used in the scan. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP Near SquareFold.Units Large
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {h c : ℤ}
    (s : Alignment.Sides A B) (d : Disjoint A B) (l : A ⊆ D) (r : B ⊆ D)
    (z : Low (Sites.board rev D) 11)
include s d l r z

theorem x_limit (p : Parts (lengthsX rev A B) h) :
    ((excess (shareX (units A) (B.card-(units B:ℤ)) h) (lengthsX rev A B)).sum : ℤ) ≤
      lost A B := by
  have := mid_count rev B
  unfold shareX
  split_ifs
  · exact shared_centers (n := 15) (a := 27) (j := 4) s d l r z (by omega) (by omega)
      (by decide) (by decide) (by decide) (fun k => k.noPeak15_27_5)
  · exact shared_centers (n := 14) (a := 29) (j := 5) s d l r z (by omega) (by omega)
      (by decide) (by decide) (by decide) (fun k => k.noPeak14_29_6)
  · exact shared_centers (n := 14) (a := 27) (j := 6) s d l r z (by omega) (by omega)
      (by decide) (by decide) (by decide) (fun k => k.noPeak14_27_7)
  · exact shared_centers (n := 15) (a := 26) (j := 7) s d l r z (by omega) (by omega)
      (by decide) (by decide) (by decide) (fun k => k.noPeak15_26_8)
  · exact shared_centers (n := 14) (a := 26) (j := 9) s d l r z (by omega) (by omega)
      (by decide) (by decide) (by decide) (fun k => k.noPeak14_26_10)
  rw [p.no_excess]
  unfold lost
  omega

theorem y_limit (p : Parts (lengthsY rev A B) c) :
    ((excess (shareY (units A) (B.card-(units B:ℤ)) c) (lengthsY rev A B)).sum : ℤ) ≤
      2*(units B:ℤ)-B.card := by
  have := mid_count rev B
  rw [show 2*(units B:ℤ)-B.card = units B - ((mids rev B).card:ℤ) by omega]
  unfold shareY
  split_ifs
  · rename_i good
    rcases good with good|good
    · exact shared_tokens (n := 15) (a := 28) (j := 2) s d l r z (by omega) (by omega)
        (by decide) (by decide) (by decide) empty15_28_3
    exact shared_tokens (n := 14) (a := 29) (j := 2) s d l r z (by omega) (by omega)
        (by decide) (by decide) (by decide) empty14_29_3
  · exact shared_tokens (n := 14) (a := 27) (j := 3) s d l r z (by omega) (by omega)
        (by decide) (by decide) (by decide) empty14_27_4
  · exact shared_tokens (n := 13) (a := 30) (j := 4) s d l r z (by omega) (by omega)
        (by decide) (by decide) (by decide) empty13_30_5
  · rename_i good
    rcases good with good|good
    · exact shared_tokens (n := 13) (a := 29) (j := 5) s d l r z (by omega) (by omega)
        (by decide) (by decide) (by decide) empty13_29_6
    exact shared_tokens (n := 14) (a := 25) (j := 5) s d l r z (by omega) (by omega)
        (by decide) (by decide) (by decide) empty14_25_6
  rw [p.no_excess]
  have := limits B
  omega

end SquareFold.Swing.Arcs
