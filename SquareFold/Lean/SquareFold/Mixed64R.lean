module

public import SquareFold.Mixed64R64

@[expose] public section
namespace SquareFold.Middle.MixedScan

theorem right : Direct.inside (Sparse.band (mixCut 23) 0 64) 31 32 31 23 = true := by
  apply Direct.of_segment
  apply Direct.join 6 R6
  apply Direct.join 7 R7
  apply Direct.join 8 R8
  apply Direct.join 9 R9
  apply Direct.join 10 R10
  apply Direct.join 11 R11
  apply Direct.join 12 R12
  apply Direct.join 13 R13
  apply Direct.join 14 R14
  apply Direct.join 15 R15
  apply Direct.join 16 R16
  apply Direct.join 17 R17
  apply Direct.join 19 R19
  apply Direct.join 22 R22
  exact R64

end SquareFold.Middle.MixedScan
