module
public import TriAPX.TestRoles

/-! Static inputs for one level of a spelled insert. The conditions
refer to indices, counts and times only. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
open Formula
variable {v n : ℕ} {P : Dimensions} {F : Formula v n} {I : P.anchors.Insert}
    {C : P.D.Catalog}

structure Listing (P : Dimensions) (F : Formula v n) (C : P.D.Catalog) extends P.Part F where
  level : Fin P.D.levels
  slot : Fin (C.count level) ≃ F.DiskId

namespace Listing
variable (B : Listing P F C)

def idOf (a : F.DiskId) : C.Id := ⟨B.level,B.slot.symm a⟩
def main (i : Fin n) := B.row (i,none)
def brief (i : Fin n) (t : Advance) := B.row (i,some t)
def atTest (i : Fin n) := testNumber (B.main i).forward
def tests (i : Fin n) (k : Fin 49) :=
  B.idOf (.inr (i,.inl ((B.atTest i).symm k)))
def checks (i : Fin n) (t : Advance) (_ : Fin 1) :=
  B.idOf (.inr (i,.inr t))
def center (i : Fin n) (t : Test) := B.pos (F.center i t,1)
def cell (i : Fin n) (t : Test) := cellIndex (B.center i t) (F.shift i t)
def shortCell (i : Fin n) (t : Advance) := cellIndex (B.center i (.inr t)) (-1)

theorem testId (i : Fin n) (t : Test) :
    B.tests i (B.atTest i t) = B.idOf (.inr (i,.inl t)) := by
  rw [tests,Equiv.symm_apply_apply]

variable (U : I.Disks C) (disk : Fin P.N → C.Id) (var : Fin v → Fin P.N)

def roles := B.roster (U.allDisks.series.level B.level) B.slot

structure Times : Prop where
  gates : ∀ a, disk (B.pos a) = B.idOf (.inl a)
  variableAt : ∀ j : ↥F.live, var j.val = B.pos (.inl j,1)
  row : ∀ i, (B.main i).Schedule U (B.tests i)
  short : ∀ i t, (B.brief i t).Schedule U (B.checks i t)
  due : ∀ i t, (B.main i).AtCell U (B.tests i) (B.atTest i t) (B.cell i t)
  check : ∀ i t, (B.brief i t).AtCell U (B.checks i t) 0 (B.shortCell i t)

end Listing

def varTable (U : I.Disks C) (disk : Fin P.N → C.Id) (var : Fin v → Fin P.N) :
    Variables U.valid.host.word v :=
  ⟨fun j => U.item (disk (var j)),fun j => P.axis (var j)⟩

end TriAPX.Patch.Dimensions
