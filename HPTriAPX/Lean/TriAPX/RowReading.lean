module
public import TriAPX.RowFamily

/-! Locate every test of the catalog in the physical row family on
the clock of the generated word. -/
@[expose] public section
namespace TriAPX.Patch.Single
open Formula Dimensions
variable (A : Single) (a : Assignment A.v)

def Indexed (B : A.P.Program A.C) := ∀ i, (A.U.first (B.x i) : ℤ) = B.start A.rail i

theorem rowsIndexed (t : Fin A.P.q) : A.Indexed (A.rows t) := by
  unfold rows
  split
  · intro i
    exact (A.installed.read A.facing _).trans (A.rowStart _ i)
  intro i
  exact Fin.elim0 i

theorem rowReadAt (t : Fin A.P.q) (i : Fin (A.rows t).n) {x : A.C.Id}
    (e : (A.rows t).x i = x) {s : ℤ} (l : 0 ≤ s) (h : s ≤ (A.C.text x).s) :
    (A.rowRun a t).atTime ((A.U.first x : ℤ)-A.rail.rowBase t+s) =
      (A.diskRun a x).atTime s := by
  subst x
  have q := (A.assignment a t).timed i l h
  have u : (A.rows t).t = t.val := A.table.timed t
  rw [u] at q
  rw [A.rowsIndexed t i]
  exact q

def rowOf (u : Request A.n) : Fin A.P.q :=
  ⟨(A.lane u).i-1,by have := (A.lane u).valid; omega⟩

theorem rowOfIndex (u : Request A.n) : (A.rows (A.rowOf u)).r.i = (A.lane u).i := by
  rw [A.rowNumber]
  exact Nat.sub_add_cancel (A.lane u).valid.1

theorem rowTest (u : Request A.n) {s : ℤ} (l : 0 ≤ s) (h : s ≤ (A.C.text (A.testDisk u)).s) :
    (A.rowRun a (A.rowOf u)).atTime
        ((A.U.first (A.testDisk u) : ℤ)-A.rail.rowBase (A.rowOf u)+s) =
      (A.diskRun a (A.testDisk u)).atTime s := by
  obtain ⟨i,e⟩ := (A.assignment a (A.rowOf u)).complete u (A.rowOfIndex u).symm
  exact A.rowReadAt a (A.rowOf u) i
    (((A.assignment a (A.rowOf u)).disk i).symm.trans (congrArg A.testDisk e)) l h

theorem readRetained (u : Request A.n) (ok : A.testDisk u ∉ A.released a)
    {s : ℤ} (l : 0 ≤ s) (h : s ≤ (A.C.text (A.testDisk u)).s) :
    (A.rowRun a (A.rowOf u)).atTime
        ((A.U.first (A.testDisk u) : ℤ)-A.rail.rowBase (A.rowOf u)+s) =
      ((A.pose a).path (A.testDisk u) (A.U.facing (A.testDisk u))).atTime s :=
  (A.rowTest a u l h).trans (A.runAt a _ ok s)

end TriAPX.Patch.Single
