module

public import FccHP.PortEcho

/-! Translate a global port query into a local one and retain the graph for the inverse lookup. -/
@[expose] public section
namespace FccHP.Port
open GraphTape (encode)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {N v m n t i j r : ℕ} {S : Type} {C : Context S} {k b : ℕ} {V : Type} [DecidableEq V]

open Occurrence

def request (a : Data) (i d : ℕ) :=
  Orbit.clock (owner a i) (packet (groups a i) (rank a i) d)

def prepare (x : Data × Data) := (request x.2 (get x.1 0) (get x.1 1),x.2)

def code (i : ℕ) := 2*i+1

theorem frameField (k : ℕ) (u a : Data) :
    pairBits (unaries k ++ u) a = unaries (code k) ++ pairBits u a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show code (k+1) = code k+1+1 by unfold code; omega]
    exact congrArg (fun t => true::true::t) ih

theorem encoded (u a : Data) :
    Machine.pair (prepare (u,a)) =
      unaries (code (code (owner a (get u 0)))) ++ unaries 1 ++
      unaries (code (groups a (get u 0))) ++ unaries (code (rank a (get u 0))) ++
      unaries (code (get u 1)) ++ [false] ++ a := by
  change pairBits (request a (get u 0) (get u 1)) a = _
  rw [request,clock,packet,endpoint,frameField,frameField,frameField,frameField,frameField]
  simp only [List.append_assoc]
  rfl

theorem codeCost {I : S → ℕ} (p : Num C k I) : Num C (k+1) (fun s => code (I s)) :=
  (((const C 2).mul p).add (const C 1)).widen (by omega)

end FccHP.Port
