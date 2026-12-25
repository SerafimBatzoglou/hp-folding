module

public import CubicHP.AmplifySize

/-! A straight-line Boolean circuit can refer to every earlier wire.
    Each gate may compute an arbitrary two-input truth table. -/
@[expose] public section
namespace CubicHP.Amplify

open Clause Constraint
variable {n : ℕ}

structure Gate (n : ℕ) where
  left : Fin n
  right : Fin n
  op : Bit → Bit → Bit

def Gate.eval (g : Gate n) (b : Assignment n) := g.op (b g.left) (b g.right)

inductive Circuit : ℕ → Type
  | out {n : ℕ} (i : Fin n) : Circuit n
  | gate {n : ℕ} (g : Gate n) (rest : Circuit (n+1)) : Circuit n

def Circuit.run : {n : ℕ} → Circuit n → Assignment n → Bool
  | _,.out i,b => decide (b i = 1)
  | _,.gate g rest,b => rest.run (Fin.cons (g.eval b) b)

def Circuit.gates : {n : ℕ} → Circuit n → ℕ
  | _,.out _ => 0
  | _,.gate _ rest => rest.gates + 1

structure Plan (n : ℕ) where
  problem : Problem
  input : Fin n → Fin problem.vars

namespace Plan

def result (i : Fin n) : Plan n where
  problem := ⟨1,n,⟨fun _ _ => i,fun _ b => decide (b 0 = 1)⟩,by decide⟩
  input := id

def values (P : Plan n) (y : P.problem.State) : Assignment n := y ∘ P.input

variable (g : Gate n) (P : Plan (n+1))

def prepend : Plan n where
  problem := {
    rows := P.problem.rows + 1
    vars := P.problem.vars
    data := {
      address := Fin.cases ![P.input g.left.succ, P.input g.right.succ, P.input 0]
        P.problem.data.address
      accepts := Fin.cases (fun b => decide (g.op (b 0) (b 1) = b 2)) P.problem.data.accepts }
    pos := Nat.succ_pos _ }
  input i := P.input i.succ

end Plan
def Circuit.compile : {n : ℕ} → Circuit n → Plan n
  | _,.out i => Plan.result i
  | _,.gate g rest => Plan.prepend g rest.compile

end CubicHP.Amplify
