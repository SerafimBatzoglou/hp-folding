module
public import TriAPX.ReleaseSet

/-! Local placement in the supply and row coordinates of Section 8,
with the wall midpoint at x = 0 and wall socket height y = 0. -/
@[expose] public section
namespace TriAPX
open Formula

def Formula.requestRow {n : ℕ} : Request n → RowId n
  | (i,.inl _) => (i,none)
  | (i,.inr t) => (i,some t)

namespace Patch.Single
open Dimensions
variable (A : Single) (a : Assignment A.v)

def lane (u : Request A.n) := A.book.row (requestRow u)
def altitude (u : Request A.n) :=
  A.P.height (A.lane u).i + if A.F.skip a u then 0 else A.P.lift (A.lane u).i
def gateSite (i : Fin A.P.N) : Site := (A.P.gate i,-A.P.T)
def testSite (u : Request A.n) : Site := (A.cellAt a u*A.P.step,A.altitude a u)

def pin : A.F.DiskId → Site
  | .inl c => A.gateSite (A.F.numbering c)
  | .inr u => A.testSite a u

def flush : A.F.DiskId → Bool
  | .inl c => A.F.columnBit a c
  | .inr _ => true

def offset (x : A.C.Id) :=
  if A.flush a (A.role x) then (0 : ℤ) else A.C.radius x.1 x.2-A.D.width-2

theorem offsetBounds (x : A.C.Id) :
    0 ≤ A.offset a x ∧ A.offset a x+A.D.width ≤ A.C.radius x.1 x.2 := by
  have b : 10^18*A.D.error ≤ A.C.radius x.1 x.2 := A.C.large x.1 x.2
  have := A.D.scales
  unfold offset
  split <;> omega

def pose : A.C.Placement where
  offset := A.offset a
  left x := (A.offsetBounds a x).1
  right x := (A.offsetBounds a x).2
  up x := (A.role x).isRight
  origin x := A.pin a (A.role x)

theorem gatePose (i : Fin A.P.N) :
    (A.pose a).origin (A.gate i) = A.gateSite i ∧
    (A.pose a).up (A.gate i) = false ∧
    (A.pose a).offset (A.gate i) =
      if A.bits a i then 0 else A.P.M-A.P.D.width-2 := by
  have e : A.F.numbering (A.F.numbering.symm i) = i := A.F.numbering.apply_symm_apply i
  change A.pin a (A.role (A.gate i)) = _ ∧ (A.role (A.gate i)).isRight = false ∧
    A.offset a (A.gate i) = _
  rw [offset,A.supplyRole,A.large,pin]
  exact ⟨congrArg A.gateSite e,rfl,rfl⟩

theorem testPose (u : Request A.n) :
    (A.pose a).origin (A.testDisk u) = A.testSite a u ∧
    (A.pose a).up (A.testDisk u) = true ∧
    (A.pose a).offset (A.testDisk u) = 0 := by
  change A.pin a (A.role (A.testDisk u)) = _ ∧ (A.role (A.testDisk u)).isRight = true ∧
    A.offset a (A.testDisk u) = 0
  rw [offset,A.testRole]
  exact ⟨rfl,rfl,rfl⟩

theorem gateFacing (i : Fin A.P.N) : A.U.facing (A.gate i) = false :=
  congrArg Prod.snd (A.gateRead i)

theorem testFacing (u : Request A.n) : A.U.facing (A.testDisk u) = !(A.lane u).forward := by
  change (A.book.reading A.rail (A.role (A.testDisk u))).2 = _
  rw [A.testRole]
  rcases u with ⟨i,t|t⟩ <;> rfl

end Patch.Single
end TriAPX
