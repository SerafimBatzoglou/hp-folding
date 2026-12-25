module

public import SquareFold.Slot19Left
public import SquareFold.Slot19Low
public import SquareFold.Slot19A
public import SquareFold.Slot19B
public import SquareFold.Slot19C
public import SquareFold.Slot19D
public import SquareFold.Slot19High

@[expose] public section
namespace SquareFold.Middle.SlotScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem right : Scan.checked (Sparse.band (slots 41) 0 64) 57 58 57 81 = true :=
  Sparse.of_segment
    (Sparse.join 10 band10
    (Sparse.join 11 band11
    (Sparse.join 12 band12
    (Sparse.join 13 band13
    (Sparse.join 14 band14
    (Sparse.join 15 band15
    (Sparse.join 16 band16
    (Sparse.join 17 band17
    (Sparse.join 18 band18
    (Sparse.join 19 band19
    (Sparse.join 20 band20
    (Sparse.join 21 band21
    (Sparse.join 22 band22
    (Sparse.join 23 band23
    (Sparse.join 24 band24
    (Sparse.join 25 band25
    (Sparse.join 26 band26
    (Sparse.join 27 band27
    (Sparse.join 28 band28
    (Sparse.join 30 band30 band64))))))))))))))))))))

theorem case19 : test 19 = true :=
  Bool.and_eq_true_iff.mpr ⟨left,right⟩

end SquareFold.Middle.SlotScan
