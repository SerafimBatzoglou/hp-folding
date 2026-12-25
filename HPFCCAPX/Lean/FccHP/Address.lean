module

public import FccHP.CodeLevels
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Place the subtree at port j in the j-th consecutive subblock.
The inverse splits a final absolute packet index into port and suffix. -/
@[expose] public section
namespace FccHP.Coding
open Alphabet
variable {r s t h i : ℕ}

abbrev Port (r i : ℕ) := Fin (arity r i)
abbrev Address (r h : ℕ) := Fin (packets r h)
abbrev Symbol (r h : ℕ) := Seven.Bits (width r h)
abbrev Rule (r i : ℕ) := Symbol r (i+1) × Port r i → Symbol r i
abbrev Rules (r : ℕ) := (i : ℕ) → Rule r i

def first (r h : ℕ) : Address r h := ⟨0,packets_pos _ _⟩

def join (j : Port r i) (z : Address r i) : Address r (i+1) :=
  finProdFinEquiv (j,z)

def split (z : Address r (i+1)) : Port r i × Address r i :=
  finProdFinEquiv.symm z

theorem split_join (j : Port r i) (z : Address r i) : split (join j z) = (j,z) :=
  finProdFinEquiv.left_inv _

theorem join_inj {j k : Port r i} {x y : Address r i}
    (eq : join j x = join k y) : j = k ∧ x = y :=
  Prod.mk.inj (finProdFinEquiv.injective eq)

def emit (gen : Rules r) : (h : ℕ) → Symbol r h → Address r h → Symbol r 0
  | 0, a, _ => a
  | i+1, a, z =>
    let v := split z
    emit gen i (gen i (a,v.1)) v.2

theorem emit_join (gen : Rules r) (a : Symbol r (i+1)) (j : Port r i) (z : Address r i) :
    emit gen (i+1) a (join j z) = emit gen i (gen i (a,j)) z := by
  rw [emit,split_join]

def Expansive (gen : Rules r) (h : ℕ) :=
  ∀ i, i < h → Expands (gen i) (2^(20*rate r i)) (2^(rate r i))

end FccHP.Coding
