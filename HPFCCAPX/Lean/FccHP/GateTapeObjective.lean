module

public import FccHP.StagesTrace

/-! Decompose the full objective tape used by the source compiler, with no change to its existing field order. -/
@[expose] public section
namespace FccHP.GateTape
open Port (endpoint Fast)
open Program Series NPComplete.CookLevin Verifier
open Format (Input)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k t n m : S → ℕ} {N T M : ℕ}

def modeBit : Threshold.Mode → Bool
  | .maximize => true
  | .minimize => false

def later (p : Input) := wires p.obj.bits ++ List.ofFn p.baseline
def inner (p : Input) := code p.obj.circuit ++ later p

theorem bits (v : Protect.Bits T) : (Format.rows Format.bit T).write v = List.ofFn v := by
  induction T with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ]
    exact congrArg (List.cons (v 0)) (ih (fun i => v i.succ))

theorem parts (p : Input) :
    p.pack = unaries p.t ++ (unaries p.n ++ (unaries p.m ++
      (modeBit p.mode :: inner p))) := by
  rw [inner,later,← bits]
  rfl

structure Objective (src : S → Data) (p : S → Input) : Prop where
  width : Value src (fun s => (p s).m)
  mode : Value src (fun s => (modeBit (p s).mode).toNat)
  circuit : RuleCost.Plan src (fun s => (p s).obj.circuit)
  digits : Column.Read src (fun s => (p s).m)
    (fun s i => Layout.rank ((p s).obj.bits i))
  baseline : Output src (fun s => List.ofFn (p s).baseline)

end FccHP.GateTape
