module

public import FccHP.CorrectCostPivot

/-! Eliminate using an indicator sum. A row without a pivot produces multiplier zero and leaves every other equation untouched. -/
@[expose] public section
namespace FccHP.CorrectCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Protect ProbeCost
open Physical (Rows Holds holds every le)
variable {S X : Type} {src a b : S → Data} {i j k t n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {D E : Type} {bits : ℕ} {pos : 0 < bits} {d o : S → ℕ}
variable {P : Source.Problem} {A : Source.Algorithm P}

open Linear (Row pivot eliminate repair loop solve fetch tab plug)
variable {J : Type} [DecidableEq J] (e : Fin N ≃ J)
  (a b : Row (F K) J)

def multiplier := ∑ i, if pivot e a = some (e i) then b.coeff (e i) / a.coeff (e i) else 0

def lower : Row (F K) J :=
  ⟨fun j => b.coeff j - multiplier e a b * a.coeff j,b.rhs - multiplier e a b * a.rhs⟩

theorem lower_none (z : pivot e a = none) : lower e a b = b := by
  simp [lower,multiplier,z]

theorem lower_some {j : J} (z : pivot e a = some j) :
    lower e a b = eliminate e a j b := by
  obtain ⟨i,rfl⟩ := e.surjective j
  simp [lower,multiplier,z,eliminate]

variable [Fintype J]
def raise (x : J → F K) (j : J) :=
  x j + if pivot e a = some j then (a.rhs - plug a x) / a.coeff j else 0

theorem raise_none (z : pivot e a = none) (x : J → F K) : raise e a x = x := by
  funext j
  simp [raise,z]

theorem raise_some {j : J} (z : pivot e a = some j) (x : J → F K) :
    raise e a x = repair e a j x := by
  funext i
  simp [raise,z,repair,Linear.adjust,eq_comm]
  split <;> simp_all
end FccHP.CorrectCost
