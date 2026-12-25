module

public import FccHP.AccessLayout

/-! Exact indexed lookups in the remaining columns, with the symbol order used by the graph writer. -/
@[expose] public section
namespace FccHP.Access
open GraphTape Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data Field unary rows finite)
variable {N v m n t i j r : ℕ} {S : Type} {C : Context S} {k b : ℕ}

def addresses (a : Data) := base a + edges a * 256
def input (a : Data) (i : ℕ) := get (a.drop (addresses a)) i
def table (a : Data) := offset a (addresses a) (arity a)
def test (a : Data) (i j : ℕ) := cell a (base a + (i*256+j))
def observe (a : Data) (i j : ℕ) := cell a (table a + (i*16+j))

variable (B : System N)

theorem addressColumn :
    (encode B).drop (addresses (encode B)) = array B.src.atInput ++ readings B := by
  have l : (predicates B).length = B.tests * 256 := mat_len _
  rw [addresses,(dimensions B).2.2,← List.drop_drop,columns,remainder,← l,List.drop_left]

theorem designated (i : Fin N) : input (encode B) i.val = (B.src.atInput i).val := by
  rw [input,addressColumn,read]

theorem readingColumn : (encode B).drop (table (encode B)) = readings B := by
  rw [table,(dimensions B).1]
  exact move _ _ _ _ (addressColumn B)

theorem predicate (i : Fin B.tests) (z : Table.Symbol × Table.Symbol) :
    test (encode B) i.val (Materialize.pairs.id z).val =
    (Iterate.flag (B.src.graph.test i z)).toNat := by
  rw [test,drop_cell,columns,remainder,predicates]
  have e := mat_at (fields B).2.2.1 (array B.src.atInput ++ readings B) i
    (Materialize.pairs.id z)
  exact e.trans (by simp [fields])

theorem reading (i : Fin N) (z : Table.Symbol) :
    observe (encode B) i.val (Number.symbol.id z).val = (Iterate.flag (B.src.read i z)).toNat := by
  rw [observe,drop_cell,readingColumn]
  have e := mat_at (fields B).2.2.2.2 [] i (Number.symbol.id z)
  rw [List.append_nil] at e
  exact e.trans (by simp [fields])
end FccHP.Access
