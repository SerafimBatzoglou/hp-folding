module
public import TriAPX.RowTests

/-! Realize an obstacle on a shortened row. A gate for this row
lies strictly earlier in the near-to-far reading of the insert. -/
@[expose] public section
namespace TriAPX
open Finset
variable {w : Word} {f : Fold w} {D : RoofData f} {E R M m e : ℤ}

structure Working (J : Journey D E R M m) where
  s : ℤ
  P : ContactPair f
  gate : Gate (D.body E R P) (D.read E R P M) M m s
  earlier : J.C.hi < P.a.1
  before : P.last < D.pair.a.2

namespace Working
variable {J : Journey D E R M m} (A : Working J) {n : ℕ}

def center := D.read E R A.P M

theorem visit (tail : Tailed w n) :
    ∃ t ∈ J.row.ticks, Passage M m A.s t.z := by
  obtain ⟨i,hi,low⟩ := J.placed.passage J.K J.scale J.lower J.reg tail J.sizes
    A.gate A.earlier A.before
  exact ⟨_,J.member hi,low⟩

theorem clear (tail : Tailed w n) (B : RowTests J.C e m) (i : Fin B.n) :
    Disjoint (D.interior E R (B.unit i)) (D.body E R A.P) := by
  apply Disjoint.mono_left (D.interior_sub ..)
  apply RoofData.avoid J.reg
  apply ContactPair.separate _ _ tail
  rw [(B.captured tail i).right B.cap]
  exact lt_of_le_of_lt ((B.limits i).2.2.trans (B.inside i).2) A.earlier

/-- Construct a working column from the surviving supply marker,
the decoded gate and the band obtained from the floor. -/
def from_supply {U : LocalUnit w} {P : ContactPair f} {W : Wall w}
    {s : ℤ} {i : ℕ} (J : Journey D E R M m)
    (cap : Isolated w) (h : U.Captured P) (sz : U.Sized e M)
    (small : 10^5 * ceilRoot (e*M) < J.T)
    (band : ∀ z ∈ P.circuit.disk, inBand M m (D.chart E R z).2)
    (fit : W.Fits D E R) (hi : i < W.n) (good : i ∉ W.bad f)
    (cost : U.approach W i s M J.T E e)
    (lo : J.C.hi < U.lo) (up : U.hi < D.pair.a.2) : Working J where
  s := s
  P := P
  gate := h.column cap sz J.sizes J.scale J.lower J.reg small band fit hi good cost
  earlier := lt_of_lt_of_le lo (h.limits sz).1
  before := by rw [h.right cap]; exact lt_of_le_of_lt (h.limits sz).2.1 up

end Working
end TriAPX
