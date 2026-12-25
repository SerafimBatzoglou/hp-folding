module
public import TriAPX.OneLevel

/-! On the one-level catalog, ordering and radius tests for all
49+46 local occurrences follow from their indices alone. -/
@[expose] public section
namespace TriAPX.Patch
open Formula Dimensions
variable {P : Dimensions} {I : P.anchors.Insert} {C : P.D.Catalog}

def Dimensions.Lane.Lengths (r : Lane P) (U : I.Disks C) {n : ℕ} (x : Fin n → C.Id) : Prop :=
  (∀ i, r.L I ≤ r.start U (x i) ∧ r.stop U (x i) ≤ r.R I) ∧
  r.L I ≤ r.R I ∧ r.R I-r.L I = r.duration + ∑ i, Lane.excess P (x i)

namespace Single
variable (A : Single) {J : A.P.anchors.Insert} (U : J.Disks A.C)

theorem testSlot (i : Fin A.n) (k : Fin 49) :
    (A.book.tests i k).2.val = 95*(A.n-1-i.val)+ (46+k.val) := by
  change 95*(A.n-1-i.val) +
    (46+(A.book.atTest i ((A.book.atTest i).symm k)).val) = _
  rw [Equiv.apply_symm_apply]

theorem main (i : Fin A.n) (h : (A.book.main i).Lengths U (A.book.tests i)) :
    (A.book.main i).Schedule U (A.book.tests i) where
  count := le_rfl
  small j := A.small i (.inl ((A.book.atTest i).symm j))
  order j k lt := by
    have l : (A.book.tests i j).2.val < (A.book.tests i k).2.val := by
      rw [A.testSlot,A.testSlot]
      omega
    exact U.ordered A.level (A.book.tests i j).2 (A.book.tests i k).2 l
  fits := h.1
  across := h.2.1
  elapsed := h.2.2

theorem checkRow (i : Fin A.n) (t : Advance)
    (h : (A.book.brief i t).Lengths U (A.book.checks i t)) :
    (A.book.brief i t).Schedule U (A.book.checks i t) where
  count := by decide
  small _ := A.small i (.inr t)
  order _ _ _ := by omega
  fits := h.1
  across := h.2.1
  elapsed := h.2.2

def RowTimes : Prop :=
  (∀ i, (A.book.main i).Lengths U (A.book.tests i)) ∧
  (∀ i t, (A.book.brief i t).Lengths U (A.book.checks i t)) ∧
  (∀ i t, (A.book.main i).AtCell U (A.book.tests i) (A.book.atTest i t) (A.book.cell i t)) ∧
  ∀ i t, (A.book.brief i t).AtCell U (A.book.checks i t) 0 (A.book.shortCell i t)

theorem timing (h : A.RowTimes U) : A.book.Times U A.gate A.variableIndex :=
  ⟨A.allocated,A.located,fun i => A.main U i (h.1 i),
    fun i t => A.checkRow U i t (h.2.1 i t),h.2.2.1,h.2.2.2⟩

def GateTimes : Prop :=
  (∀ i, A.P.Linked U i (A.gate i)) ∧ ∀ i f,
    U.first (A.gate i) + (A.C.text (A.gate i)).s ≤ J.data.pos (A.P.firstTurn f)

theorem supply (h : A.GateTimes U) : A.P.Supply U A.gate := ⟨A.large,h⟩

end Single
end TriAPX.Patch
