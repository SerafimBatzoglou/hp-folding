module

public import FccHP.CorrectCostMultiplier

/-! A forward state is the remaining row list. Show that one reverse step on the exact shorter solve agrees with the recursive solver on all systems. -/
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

def shrink : List (Row (F K) J) → List (Row (F K) J)
  | [] => []
  | r::rs => rs.map (lower e r)

def stage (L : List (Row (F K) J)) : ℕ → List (Row (F K) J)
  | 0 => L
  | j+1 => shrink e (stage L j)

theorem stage_size (L : List (Row (F K) J)) (j : ℕ) :
    (stage e L j).length = L.length-j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [stage]
    cases k : stage e L j <;> rw [k] at ih <;> simp [shrink] at * <;> omega

variable [Fintype J]

theorem solve_cons (L : List (Row (F K) J)) :
    solve e (a::L) = raise e a (solve e (shrink e (a::L))) := by
  rw [Linear.solve,List.length_cons,loop,shrink]
  cases z : pivot e a with
  | none =>
    rw [raise_none e a z]
    have m : lower e a = id := funext (fun b => lower_none e a b z)
    rw [m,List.map_id_fun]
    rfl
  | some i =>
    rw [raise_some e a z]
    have m : lower e a = eliminate e a i := funext (fun b => lower_some e a b z)
    rw [m,Linear.solve,List.length_map]
    exact Linear.tab_eq _ _

theorem solve_nil : solve e ([] : List (Row (F K) J)) = fun _ => 0 := by
  rw [Linear.solve,List.length_nil,loop,Linear.tab_eq]
end FccHP.CorrectCost
