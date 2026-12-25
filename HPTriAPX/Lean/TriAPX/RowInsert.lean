module
public import TriAPX.RowLeads

/-! Schedule of a single row, expressed entirely on the insert
clock. Tests are indexed by increasing final backbone position. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions.Lane
open RowClock Finset
variable {P : Dimensions} {I : P.anchors.Insert} {C : P.D.Catalog} (r : Lane P) (U : I.Disks C)

def duration := rowLength P.M P.T r.i (P.lift r.i) P.cells r.left r.right r.budget 0
def cell (j : ℤ) := cellTime P.M P.T r.i (P.lift r.i) P.step r.left 0 j - P.port
def start (x : C.Id) := if r.forward then -((U.first x : ℤ)+(C.text x).s) else (U.first x : ℤ)
def stop (x : C.Id) := if r.forward then -(U.first x : ℤ) else (U.first x : ℤ)+(C.text x).s

def excess (P : Dimensions) {C : P.D.Catalog} (x : C.Id) := ((C.text x).s : ℤ)-2*P.port

structure Schedule {n : ℕ} (x : Fin n → C.Id) : Prop where
  count : n ≤ 49
  small : ∀ i, C.radius (x i).1 (x i).2 = P.m
  order : ∀ i j, i < j → U.first (x j)+(C.text (x j)).s < U.first (x i)
  fits : ∀ i, r.L I ≤ r.start U (x i) ∧ r.stop U (x i) ≤ r.R I
  across : r.L I ≤ r.R I
  elapsed : r.R I - r.L I = r.duration + ∑ i, excess P (x i)

variable {r U} {n : ℕ} {x : Fin n → C.Id}

def items (U : I.Disks C) (x : Fin n → C.Id) := fun i => U.item (x i)

theorem intervals (r : Lane P) (U : I.Disks C) (a : C.Id) :
    enter r.forward U.anchors.zero (U.item a) = r.start U a ∧
    leave r.forward U.anchors.zero (U.item a) = r.stop U a ∧
    ((U.item a).hi.val : ℤ)-(U.item a).lo.val = (C.text a).s :=
  RowClock.disk (U.clock a).1 (U.clock a).2 r.forward

theorem correction (U : I.Disks C) (x : Fin n → C.Id) (j : Fin n) :
    saving (items U x) (2*P.port) j = excess P (x j) := by
  have a := U.clock (x j)
  unfold saving items excess
  omega

namespace Schedule
variable (h : r.Schedule U x)
include h

theorem balance :
    Balance (items U x) r.forward U.anchors.zero (r.L I) (r.R I) (2*P.port) r.duration where
  order i j lt := by
    have := h.order i j lt
    have := (U.clock (x i)).2
    have := (U.clock (x j)).1
    unfold items
    exact Fin.lt_def.mpr (by omega)
  fits i := by
    unfold items
    rw [(intervals r U (x i)).1,(intervals r U (x i)).2.1]
    exact h.fits i
  across := h.across
  elapsed := by simp only [correction]; exact h.elapsed

end Schedule
end TriAPX.Patch.Dimensions.Lane
