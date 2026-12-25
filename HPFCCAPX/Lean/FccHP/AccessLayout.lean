module

public import FccHP.AccessBits

/-! Recover dimensions and both endpoint arrays by rank among the first 3+2m unary fields. -/
@[expose] public section
namespace FccHP.Access
open GraphTape Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data Field unary rows finite)
variable {N v m n t i j r : ℕ} {S : Type} {C : Context S} {k b : ℕ}

def arity (a : Data) := get a 0
def names (a : Data) := get a 1
def edges (a : Data) := get a 2
def lhs (a : Data) (i : ℕ) := get a (3+i)
def rhs (a : Data) (i : ℕ) := get a (3+(edges a+i))
def base (a : Data) := boundary a (3+(edges a+edges a))

variable (B : System N)

def predicates := matrix (fields B).2.2.1
def readings := matrix (fields B).2.2.2.2
def remainder := predicates B ++ (array B.src.atInput ++ readings B)
def data := array B.src.graph.left ++ (array B.src.graph.right ++ remainder B)

theorem layout : encode B = unary.write N ++ (unary.write B.vars ++
    (unary.write B.tests ++ data B)) := rfl

theorem dimensions : arity (encode B) = N ∧ names (encode B) = B.vars ∧
    edges (encode B) = B.tests := by
  rw [arity,names,edges,layout,first,later,first,later,later,first]
  exact ⟨rfl,rfl,rfl⟩

theorem row (j : ℕ) : get (encode B) (3+j) = get (data B) j := by
  rw [layout,Nat.add_comm,later,later,later]

theorem left (i : Fin B.tests) : lhs (encode B) i.val = (B.src.graph.left i).val := by
  rw [lhs,row,data,read]

theorem right (i : Fin B.tests) : rhs (encode B) i.val = (B.src.graph.right i).val := by
  rw [rhs,(dimensions B).2.2,row,data,beyond,read]

theorem cut (x j : ℕ) (a : Data) :
    (unary.write x ++ a).drop (boundary (unary.write x ++ a) (j+1)) =
      a.drop (boundary a j) := by
  rw [skip,← Format.length_nat,← List.drop_drop,List.drop_left]

theorem columns : (encode B).drop (base (encode B)) = remainder B := by
  rw [base,(dimensions B).2.2,layout,Nat.add_comm 3,cut,cut,cut,data,pass,
    ← List.drop_drop,List.drop_left,endOf,List.drop_left]
end FccHP.Access
