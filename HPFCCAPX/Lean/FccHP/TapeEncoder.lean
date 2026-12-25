module

public import FccHP.TapeModulus
public import FccHP.GraphPacking

/-! The deterministic packet encoder agrees with the proved field construction at every level. -/
@[expose] public section
namespace FccHP.Tape
open Polynomial Coding
variable {K : Type} [Field K] {x : K} {a b : List K} {n : ℕ}

variable {r i g D : ℕ}

def rule (big : Large r) (i : ℕ) : Rule r i :=
  fieldBits (k := 20*rate r i) (b := 2*rate r i) (Tower.number big i) ∘
    calcTuple (modulus (Tower.fieldAt r i).mark (Tower.depth r i*8))
      (20*rate r i) (Tower.number big i)

theorem rule_eq (big : Large r) (i : ℕ) : rule big i = (Tower.stage big i).rule := by
  let s := Tower.stage big i
  have p : 0 < width r (i+1) := by rw [Tower.width_eq big]; positivity
  have e : poly (modulus (Tower.fieldAt r i).mark (Tower.depth r i*8)) = s.modulus :=
    modulus_eq _ _
  funext x
  exact congrArg (fieldBits (k := 20*rate r i) (b := 2*rate r i) (Tower.number big i))
    (tuple_eq e s.monic s.degree p (Tower.number big i) x)

theorem rules_eq (big : Large r) : rule big = rules (Tower.stage big) :=
  funext (rule_eq big)

theorem expansive (big : Large r) (h : ℕ) : Expansive (rule big) h := by
  rw [rules_eq]
  exact Tower.expansion big h

def encode (big : Large r) (n : ℕ) :=
  Tripartite.code (rule big) (Tripartite.rootID (n := n) big)

theorem encode_eq (big : Large r) (n : ℕ) :
    encode big n = Tripartite.numberedCode big (Tower.stage big) n := by
  rw [encode,rules_eq]
  rfl
end FccHP.Tape
