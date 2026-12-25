module

public import SquareFold.Final61L64

@[expose] public section
namespace SquareFold.Middle.FinalScan

theorem inside : Direct.inside (Sparse.band (finalCut 22) 0 64) 30 30 30 22 = true := by
  apply Direct.of_segment
  apply Direct.join 5 L5
  apply Direct.join 6 L6
  apply Direct.join 7 L7
  apply Direct.join 8 L8
  apply Direct.join 9 L9
  apply Direct.join 10 L10
  apply Direct.join 11 L11
  apply Direct.join 12 L12
  apply Direct.join 13 L13
  apply Direct.join 14 L14
  apply Direct.join 15 L15
  apply Direct.join 16 L16
  apply Direct.join 17 L17
  apply Direct.join 19 L19
  apply Direct.join 22 L22
  exact L64

theorem both : Direct.both (Sparse.band (finalCut 22) 0 64) 0 = true :=
  Bool.and_eq_true_iff.mpr ⟨inside,inside⟩

end SquareFold.Middle.FinalScan
