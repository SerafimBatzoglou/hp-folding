module

public import SquareHP.ReadVisit
public import SquareHP.Sequence

/-! Fix one compatible choice of all object visits and inter-column
    links. Only the cost up to the first visit is supplied separately. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance)

def lastObj := A.s.m+A.s.objectCount-1

theorem object_range {i : ℕ} : i ∈ A.objects ↔ A.s.m ≤ i ∧ i ≤ A.lastObj := by
  rw [A.object_iff]
  have := A.s.object_bounds
  unfold lastObj
  omega

theorem first_object : A.s.m ∈ A.objects := by
  have := A.s.object_bounds
  rw [A.object_iff]
  omega

theorem last_object : A.lastObj ∈ A.objects :=
  A.object_range.mpr ⟨(A.object_range.mp A.first_object).2,le_rfl⟩

namespace Assignment
variable {A} (P : A.Assignment) {i j : ℕ} {c : Costs}

def priorCost (c : Costs) (i : ℕ) := if i = A.s.m then c else P.prefixCost (i-1)

def startPort (i : ℕ) := southPort (P.visitR i) (96*A.s.unitZ)
def endPort (i : ℕ) := westPort (P.portW i) (P.level i)
def exitSites (i : ℕ) := (P.visitBox i).outbound

structure VisitList (c : Costs) where
  H : ℕ → Regions
  L : ℕ → Regions
  D : ℕ → Regions
  n : ℕ → Costs
  shuttles : P.Shuttles H
  paths : ∀ i ∈ A.objects, P.VisitPaths i (P.priorCost c i) (n i) (L i) (D i)

theorem prior_next (m : i ∈ A.objects) (c : Costs) : P.priorCost c (i+1) = P.prefixCost i := by
  have a := (A.object_range.mp m).1
  rw [priorCost,ite_eq_right (by omega),Nat.add_sub_cancel]

theorem visit_list (h : A.Small c 8000) : Nonempty (P.VisitList c) := by
  have small (i : ℕ) (m : i ∈ A.objects) : A.Small (P.priorCost c i) 8000 := by
    have a := A.object_range.mp m
    unfold priorCost
    split
    · exact h
    have w := P.prefix_small (i := i-1) (A.object_range.mpr (by omega)) (A.object_range.mpr (by omega))
    exact w
  have each (i : ℕ) (m : i ∈ A.objects) := P.visit_paths m (small i m)
  choose! n L D u using each
  obtain ⟨H,q⟩ := P.shuttles
  exact ⟨⟨H,L,D,n,q,u⟩⟩

def atVisit (i : ℕ) (p : Site) :=
  P.PassRegion (A.s.visitAt i) p ∧ P.colL i ≤ p.1 ∧ p.1 ≤ P.colR i

namespace VisitList
variable {P} (V : P.VisitList c)

def C (i : ℕ) := P.coreSites i (V.D i)
def link (i : ℕ) := throughSites (P.exitSites i) (V.H i) (V.L (i+1))

theorem read (m : i ∈ A.objects) :
    Spelled (A.plan.timer 10) P.sacrificed (A.markIn i) (A.endAt i)
      (P.startPort i) (P.endPort i) (V.C i) :=
  VisitPaths.core P (V.paths i m) m

end VisitList
end Assignment
end SquareHP.Rails.Instance
