module

public import FccHP.FormatCircuit

/-! Canonical finite objective circuit descriptions and exact rejection. -/
@[expose] public section
namespace FccHP.Format
open Verifier Protect Valuation Threshold
variable {X Y : Type} {n t m : ℕ}

structure Input where
  t : ℕ
  n : ℕ
  m : ℕ
  data : Body t n m

namespace Input
variable (x : Input)

def obj : Objective x.t x.n x.m := ⟨x.data.2.1,x.data.2.2.1⟩

def baseline : Bits x.t := x.data.2.2.2

def mode := x.data.1

def pack : Data :=
  unary.write x.t ++ (unary.write x.n ++ (unary.write x.m ++ (body x.t x.n x.m).write x.data))

def read (a : Data) : Option (Input × Data) := do
  let (t,bs) ← unary.read a
  let (n,cs) ← unary.read bs
  let (m,ds) ← unary.read cs
  let (x,es) ← (body t n m).read ds
  return (⟨t,n,m,x⟩,es)

theorem round (xs : Data) : read (x.pack ++ xs) = some (x,xs) := by
  simp only [pack,List.append_assoc,read,unary.law,Option.bind_eq_bind,Option.bind_some,Field.law]
  rfl

def parse (a : Data) : Option Input :=
  match read a with
  | some (y,[]) => if y.pack = a then some y else none
  | _ => none

theorem parse_pack : parse x.pack = some x := by
  have e := x.round []
  rw [List.append_nil] at e
  simp [parse,e]

theorem parse_iff (a : Data) : parse a = some x ↔ a = x.pack := by
  refine ⟨fun h => ?_,fun e => e.symm ▸ x.parse_pack⟩
  unfold parse at h
  split at h
  · split at h
    · cases h
      exact Eq.symm (by assumption)
    contradiction
  contradiction

theorem lengths : x.t+x.n+x.m+3 ≤ x.pack.length ∧
    x.pack.length ≤ 3*(x.t+x.n+x.m+3)^2 := by
  simp only [pack,List.length_append,length_nat]
  refine ⟨by omega, le_trans (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_left (length_body x.data) _) _) _) ?_⟩
  ring_nf
  omega

end Input

end FccHP.Format
