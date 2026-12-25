module

public import HP3D.ReturnRealized

/-! Put every required donor in a tested column. Reserve the reversed triple only in the short-only regime. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace LocalPath
open Grid Lower FccHP Face

def extraX (k : ℕ) : ℤ := if k < 4 then -1 else 2

def Tested (k : ℕ) (i j : Side) (x z : ℤ) :=
  ((x=0 ∨ x=1) ∧ -(i.1:ℤ) ≤ z ∧ z ≤ j.1 ∧ z ≠ 0) ∨
  (x=2 ∧ z= -1 ∧ i.2 = true) ∨ (x=extraX k ∧ z=1 ∧ j.2 = true)

def supplied (k : ℕ) (i j : Side) (z : Site) :=
  ∃ x y t : ℤ, Tested k i j x t ∧ 0 ≤ y ∧ y ≤ 2 ∧ z = site (pt x y t)

theorem coverage {k : ℕ} {plus : Bool} {i j : Side} {r : Route}
    (h : Route.allowed k plus i j r) : ∀ z ∈ stock k i j r, supplied k i j z := by
  have p (x y t : ℤ) (a : Tested k i j x t) (b : 0 ≤ y) (c : y ≤ 2) :
      supplied k i j (site (pt x y t)) := ⟨x,y,t,a,b,c,rfl⟩
  cases r <;> simp only [Route.allowed] at h
  all_goals
    intro z hz
    simp only [stock,positiveBank,donors,donor,Face.sign,Bool.false_eq_true,ite_false,ite_true,
      mem_union,mem_insert,mem_singleton,notMem_empty,or_false] at hz
  all_goals try split_ifs at hz
  all_goals
    repeat' (rcases hz with hz|hz)
    all_goals try contradiction
    all_goals apply p <;> try decide
    all_goals simp [Tested,extraX] at *; try omega
  all_goals exact ⟨by omega,by assumption⟩

end LocalPath

end HP3D.Profile.Runs.Returns
