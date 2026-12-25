module
public import TriAPX.SpineReading

/-! Verify the full closed interval of each test inside the serpentine
path. The statement also holds for the thin release route. -/
@[expose] public section
namespace TriAPX.Patch.Single
open Formula Dimensions
variable (A : Single) (a : Assignment A.v) {s : ℤ}

theorem inLeg (t : Fin A.P.q) (i : Fin (A.rows t).n) (l : 0 ≤ s)
    (r : s ≤ (A.C.text ((A.rows t).x i)).s) :
    let u := (A.U.first ((A.rows t).x i) : ℤ)-A.rail.legTime t+s
    0 ≤ u ∧ u ≤ (A.leg a t).len := by
  have e : (A.rows t).t = t.val := A.table.timed t
  have w : A.rail.rowLen t = (A.rows t).len := A.table.row t
  have g := (A.rows t).fits A.rail i
  rw [e,Program.width] at g
  dsimp only
  rw [A.rowsIndexed t i,A.rail.oldTime t.isLt,A.ordinaryLeg a t.isLt,A.rowTime,w]
  omega

theorem testInLeg (u : Request A.n) (l : 0 ≤ s)
    (r : s ≤ (A.C.text (A.testDisk u)).s) :
    let t := A.rowOf u
    let v := (A.U.first (A.testDisk u) : ℤ)-A.rail.legTime t+s
    0 ≤ v ∧ v ≤ (A.leg a t).len := by
  obtain ⟨i,e⟩ := (A.assignment a (A.rowOf u)).complete u (A.rowOfIndex u).symm
  have k := ((A.assignment a (A.rowOf u)).disk i).symm.trans (congrArg A.testDisk e)
  have p := A.inLeg a (A.rowOf u) i l
  rw [k] at p
  exact p r

theorem serpentTest (u : Request A.n) (l : 0 ≤ s)
    (r : s ≤ (A.C.text (A.testDisk u)).s) :
    let v := (A.U.first (A.testDisk u) : ℤ)-A.serpStart+s
    0 ≤ v ∧ v ≤ (A.serpent a).len ∧
    (A.serpent a).atTime v = (A.diskRun a (A.testDisk u)).atTime s := by
  have p := A.testInLeg a u l r
  obtain ⟨g,h,e⟩ := A.onLeg a (A.rowOf u).isLt.le p.1 p.2
  exact ⟨g,h,e.trans (A.legTest a u l r)⟩

end TriAPX.Patch.Single
