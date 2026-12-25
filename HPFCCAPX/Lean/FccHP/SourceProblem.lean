module

public import FccHP.SourceEvaluator

/-! A binary optimization source with polynomially bounded witnesses and a constant-factor algorithm. -/
@[expose] public section
namespace FccHP.Source
open Turing TM0 NPComplete.CookLevin
open Format (Data)
variable {u a : Data} {m n t k : ℕ} {X Y : Type}

open Verifier Protect

open Threshold

structure Problem where
  valid : Data → Prop
  mode : Mode
  value : Eval

namespace Problem

def good (P : Problem) (u a : Data) (R : ℚ) :=
  ∃ v, P.value (u,a) = some v ∧ ∀ y z, P.value (u,y) = some z → P.mode.near R v z

end Problem

/-- All complexity fields concern the original source. There is no circuit, geometric
    hypothesis or reduction algorithm in this record. -/
structure Algorithm (P : Problem) where
  domain : InP id P.valid
  length : Polynomial ℕ
  bound : ∀ u, P.valid u → ∀ y z, P.value (u,y) = some z → y.length ≤ length.eval u.length
  evaluator : Evaluator P.value
  solve : Data → Data
  runtime : TM0ComputableInPolyTime id id solve
  b : ℕ
  lower : 2 ≤ b
  baseline : ∀ u, P.valid u → P.good u (solve u) b

variable {P : Problem} (A : Algorithm P)

namespace Algorithm

abbrev labels := Cell A.evaluator.toTM0ComputableAux

def alphabet := Fintype.card A.labels

noncomputable def index : A.labels ≃ Fin A.alphabet := Fintype.equivFin _

def cap (u : Data) := A.length.eval u.length

noncomputable def bus (u : Data) := Compiler.build A.evaluator A.index u (A.cap u)

noncomputable def input (u : Data) : Format.Input :=
  ⟨A.cap u+1,(A.bus u).bank.n,limit u (A.cap u) +
    A.evaluator.time.eval (limit u (A.cap u)),P.mode,
    (A.bus u).objective.circuit,(A.bus u).objective.bits,pad (A.cap u) (A.solve u)⟩

theorem correct (u : Data) (w : Bits (A.cap u+1)) :
    P.value (u,unpack w) =
      if (A.input u).obj.circuit.accept w then some ((A.input u).obj.value w) else none :=
  (Compiler.output A.evaluator A.index u w).symm

theorem exact (u : Data) (w : Bits (A.cap u+1)) (z : ℕ) :
    P.value (u,unpack w) = some z ↔
      (A.input u).obj.circuit.accept w = true ∧ (A.input u).obj.value w = z := by
  rw [A.correct]
  split <;> simp_all

end Algorithm

end FccHP.Source
