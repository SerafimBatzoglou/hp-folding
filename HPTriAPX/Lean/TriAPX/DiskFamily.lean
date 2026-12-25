module
public import TriAPX.TestClear

/-! All disk routes of the generated word in near-to-far reading.
The family is pairwise disjoint, with the original traces retained
at every catalog entry outside the computed release set. -/
@[expose] public section
namespace TriAPX

theorem Route.readSites (r : Route) (b : Bool) (z : Site) :
    (r.facing b).visits z ↔ r.visits z := by
  cases b
  · exact Iff.rfl
  exact r.reverse_visits z

theorem Route.readLen (r : Route) (b : Bool) : (r.facing b).len = r.len := by
  cases b <;> rfl

private theorem facingAt {D : DiskLabels} {C : D.Catalog} (Z : C.Placement)
    (x : C.Id) (b : Bool) (t : ℤ) :
    ((Z.path x true).facing b).atTime t = (Z.path x (!b)).atTime t := by
  cases b <;> simp [DiskLabels.Catalog.Placement.path,Route.facing,Route.reverse,Route.placed]

namespace Patch.Single
open Formula Dimensions
variable (A : Single) (a : Assignment A.v)

def diskRun (x : A.C.Id) :=
  match A.role x with
  | .inl c => A.supplyRun a (A.F.numbering c)
  | .inr u => (A.testRun a u).facing (A.lane u).forward

theorem runGate (i : Fin A.P.N) :
    A.diskRun a (A.gate i) = A.supplyRun a i := by
  rw [diskRun,A.supplyRole]
  exact congrArg (A.supplyRun a) (A.F.numbering.apply_symm_apply i)

theorem runTest (u : Request A.n) :
    A.diskRun a (A.testDisk u) = (A.testRun a u).facing (A.lane u).forward := by
  rw [diskRun,A.testRole]

theorem casesOf (x : A.C.Id) :
    (∃ i, x = A.gate i) ∨ ∃ u, x = A.testDisk u := by
  have h := A.recover x
  cases e : A.role x with
  | inl c =>
    rw [e] at h
    exact Or.inl ⟨A.book.pos c,h.symm.trans (A.allocated c).symm⟩
  | inr u => rw [e] at h; exact Or.inr ⟨u,h.symm⟩

theorem runLength (x : A.C.Id) : (A.diskRun a x).len = (A.C.text x).s := by
  rcases A.casesOf x with ⟨i,rfl⟩|⟨u,rfl⟩
  · rw [A.runGate,(A.supplyEnds a i).2.2,A.gateLen]
  rw [A.runTest,Route.readLen,(A.testSame a u).2.2]

theorem runAt (x : A.C.Id) (ok : x ∉ A.released a) (t : ℤ) :
    (A.diskRun a x).atTime t = ((A.pose a).path x (A.U.facing x)).atTime t := by
  rcases A.casesOf x with ⟨i,rfl⟩|⟨u,rfl⟩
  · exact (congrArg (fun r : Route => r.atTime t) (A.runGate a i)).trans
      (congrArg (fun b => ((A.pose a).path (A.gate i) b).atTime t) (A.gateFacing i).symm)
  rw [A.releaseTest] at ok
  simp only [A.runTest,A.testFacing,testRun,ok]
  exact facingAt (A.pose a) (A.testDisk u) _ _

theorem disjoint {x y : A.C.Id} (ne : x ≠ y) {z : Site} (h : (A.diskRun a x).visits z)
    (k : (A.diskRun a y).visits z) : False := by
  rcases A.casesOf x with ⟨i,rfl⟩|⟨u,rfl⟩ <;>
    rcases A.casesOf y with ⟨j,rfl⟩|⟨v,rfl⟩
  · rw [A.runGate] at h k
    exact A.gateDisjoint a i (fun e => ne (congrArg A.gate e)) h k
  · rw [A.runGate] at h
    rw [A.runTest,Route.readSites] at k
    exact A.avoidsTest a i v k h
  · rw [A.runGate] at k
    rw [A.runTest,Route.readSites] at h
    exact A.avoidsTest a j u h k
  rw [A.runTest,Route.readSites] at h k
  exact A.testDisjoint a (fun e => ne (congrArg A.testDisk e)) h k

end Patch.Single
end TriAPX
