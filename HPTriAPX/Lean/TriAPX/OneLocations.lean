module
public import TriAPX.CatalogOrder

/-! At one level the disk identities exhaust the gate and row slots.
Their computed order is the reverse of near-to-far order. -/
@[expose] public section
namespace TriAPX.Patch.Single
open Formula Dimensions
variable (A : Single)

theorem gateStart (i : Fin A.P.N) : A.first (A.gate i) = A.rail.enter i :=
  by rw [first,A.gateRead]

theorem rowStart (a : RowId A.n) (k : Fin (A.book.program a).n) :
    A.first ((A.book.program a).x k) = (A.book.program a).start A.rail k :=
  congrArg Prod.fst (A.rowRead a k)

theorem slot (x : A.C.Id) : A.rail.Slot (A.first x) (A.first x+(A.C.text x).s) := by
  rcases A.covers x with ⟨i,e⟩|⟨a,k,e⟩
  · rw [e,A.gateStart,A.gateLen]
    exact Or.inl ⟨i,i.isLt,rfl,rfl⟩
  rw [e,A.rowStart]
  exact (A.book.program a).slot (A.rowLen a) k

theorem rowBounds (a : RowId A.n) (i : Fin (A.book.program a).n) :
    let B := A.book.program a
    A.rail.rowBase B.t < A.first (B.x i) ∧
    A.first (B.x i)+(A.C.text (B.x i)).s < A.rail.rowBase B.t + A.rail.rowLen B.t := by
  dsimp only
  rw [A.rowStart,A.rowLen]
  exact (A.book.program a).fits A.rail i

theorem rowReverse (a b : RowId A.n) (i : Fin (A.book.program a).n) (j : Fin (A.book.program b).n)
    (h : ((A.book.program a).x i).2.val < ((A.book.program b).x j).2.val) :
    A.first ((A.book.program b).x j)+(A.C.text ((A.book.program b).x j)).s <
    A.first ((A.book.program a).x i) := by
  rcases A.rowOrder a b i j h with t|⟨e,l⟩
  · exact ((A.rowBounds b j).2.trans (A.rail.rowOrder t)).trans (A.rowBounds a i).1
  subst b
  rw [A.rowStart,A.rowStart]
  exact (A.book.program a).reverse A.rail i j l

theorem reverse (x y : A.C.Id) (h : x.2.val < y.2.val) :
    A.first y+(A.C.text y).s < A.first x := by
  rcases A.covers x with ⟨i,rfl⟩|⟨a,i,rfl⟩ <;>
    rcases A.covers y with ⟨j,rfl⟩|⟨b,j,rfl⟩
  · rw [A.gateIndex,A.gateIndex] at h
    rw [A.gateStart,A.gateLen,A.gateStart]
    exact A.rail.gateOrder (i := j) (j := i) (by omega)
  · rw [A.gateIndex] at h
    exact absurd (A.rowBefore b j) (not_lt.mpr ((Nat.le_add_right _ _).trans h.le))
  · rw [A.gateStart,A.gateLen]
    exact ((A.rail.beforeBase j.isLt).trans
      (A.rail.rowRange (A.book.program a).time).1).trans (A.rowBounds a i).1
  exact A.rowReverse a b i j h

theorem installed : A.rail.Located A.first where
  slot := A.slot
  levels x y ne := absurd ((A.onlyLevel x).trans (A.onlyLevel y).symm) ne
  order l i j lt := A.reverse ⟨l,i⟩ ⟨l,j⟩ lt

def U := A.installed.U A.facing

theorem gateTimes : A.GateTimes A.U :=
  ⟨fun i => A.installed.link A.facing i _ (A.gateStart i),
    fun i => A.installed.precedes A.facing i _ (A.gateStart i) (A.gateLen i)⟩

end TriAPX.Patch.Single
