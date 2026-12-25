module

public import FccHP.RepeatCostGraph

/-! Pin the repeated graph to the exact single-word specification of the hard-ratio branch. Its generation uses no semantic promise about the source. -/
@[expose] public section
namespace FccHP.RepeatCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Tripartite Graded
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {g t : S → Fin K → ℕ} {H : ∀ s i, Tripartite (Fin (t s i)) (g s i)}

open Coding Threshold Valuation

def encode {r : ℕ} (big : Large r) (G : Tripartite (Fin N) M) :=
  Format.letters ((G.family (Tape.encode big N)).word big.bits_pos)

def prepared (R : ℚ) (K L u : ℕ) (p : Input) :=
  graph R K L (Verifier.scale K L u) p

theorem hard {b : ℕ} (h : 2 ≤ b) (v : 1 < R) (q : R < b) (s : Format.Source) :
    let u := level b h R
    let K := count b u
    let L := Compare.target 16
    Format.letters (s.target h v) =
      encode (parameter_ok K (Test.target (2*4) (32*L)) u).1 (prepared R K L u s.val) := by
  rw [Format.Source.target,Objective.word,Objective.compile,Objective.Presents.program,
    Problem.Plan.program,ite_eq_right (not_le.mpr q),Verifier.compile_eq]
  rfl

variable {P : Source.Problem} (A : Source.Algorithm P)

theorem fromSource (h : 1 < R) (K u : ℕ) :
    TorusCost.Plan id (fun a => prepared R K (Compare.target 16) u (A.input a)) := by
  have z : Output id (Keep.description A) := ⟨_,Keep.source A,fun _ => rfl⟩
  exact fromInput (p := A.input) z h K _ (Compare.target_positive 16)

theorem planned (h : 1 < R) (q : R < A.b) :
    let u := level A.b A.lower R
    let K := count A.b u
    let L := Compare.target 16
    let G := fun a => prepared R K L u (A.input a)
    TorusCost.Plan id G ∧ ∀ a, P.valid a →
      A.instanceMap h a =
        encode (parameter_ok K (Test.target (2*4) (32*L)) u).1 (G a) := by
  refine ⟨fromSource A h _ _,fun a w => ?_⟩
  have e : Format.validate (A.input a).pack = some (A.source w) :=
    (Format.validate_iff _ _).mpr rfl
  rw [Source.Algorithm.instanceMap,Format.instanceMap,e]
  exact hard A.lower h q (A.source w)

end FccHP.RepeatCost
