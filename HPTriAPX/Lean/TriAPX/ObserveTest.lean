module
public import TriAPX.Working

/-! Produce a scheduled trial, including both auxiliary passages,
from actual earlier columns and a test in the row's shortcut list. -/
@[expose] public section
namespace TriAPX
open Finset
variable {w : Word} {f : Fold w} {D : RoofData f} {E R M m e : ℤ}
    {J : Journey D E R M m} {n : ℕ}

/-- The next test terminal in the physical left-to-right reading. -/
def RowTests.entry {P : ContactPair f} {C : Chord P} (B : RowTests C e m) (i : Fin B.n) :=
  if C.y.1 < C.x.2 then (B.item i).lo else (B.item i).hi

theorem Journey.trial (tail : Tailed w n) (B : RowTests J.C e m)
    (eq : J.K = B.skips) (i : Fin B.n)
    (band : ∀ z ∈ (B.unit i).circuit.disk, inBand M m (D.chart E R z).2)
    (L A H : Working J) (left : L.s+40*M ≤ A.s) (right : A.s+40*M ≤ H.s)
    {u : ℤ} (offset : -500000*M ≤ u ∧ u ≤ 500000*M) (due : J.due (B.entry i) A.s u) :
    ∃ V : Trial J.row, V.s = A.s ∧ V.o = A.center ∧ V.post = H.s ∧
      V.entry = J.atIndex (B.entry i) ∧ V.lead ∧ V.schedule u := by
  obtain ⟨t,ht,low⟩ := H.visit tail
  obtain ⟨b,hb,first⟩ := L.visit tail
  have terminal : B.entry i = (B.item i).lo ∨ B.entry i = (B.item i).hi := by
    unfold RowTests.entry
    split <;> simp
  have mem : B.entry i ∈ J.K.keep := by
    rw [eq]
    rcases terminal with a|a
    · rw [a]; exact (B.terminals i).1
    rw [a]; exact (B.terminals i).2
  let V : Trial J.row := {
    s := A.s
    o := A.center
    gateSites := D.body E R A.P
    gate := A.gate
    testSites := D.interior E R (B.unit i)
    center := D.read E R (B.unit i) m
    entry := J.atIndex (B.entry i)
    atTest := J.member mem
    test := (B.captured tail i).test B.cap (B.sized i) J.reg terminal band
    clear := A.clear tail B i
    post := H.s
    exit := t
    atExit := ht
    low := low
    gap := right }
  exact ⟨V,rfl,rfl,rfl,rfl,⟨b,hb,L.s,first,left⟩,offset.1,offset.2,J.timed due⟩

end TriAPX
