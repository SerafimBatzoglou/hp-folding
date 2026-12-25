module

public import FccHP.TemplateRank

/-! Specialize the template to the two remaining outputs of GraphRow. Its only variable-sized inputs are identifiers. -/
@[expose] public section
namespace FccHP.Template
open Table Table.Network
variable {V W I A : Type}

open GraphRow Iterate
variable {N : ℕ} (B : System N) (t : ℕ) (i : Fin (checksNum B.tests N t).size)

def edge := (checksNum B.tests N t).id.symm i

def graph := Compare.network B.src Iterate.binary t

def localQuery :=
  let e := edge B t i
  let g := graph B t
  let p := Compare.pins Table.Symbol B.tests N t Iterate.binary
  template (g.test e.1) (p ∘ endpoints g e.1) e.2

theorem accepts (x : Table.Symbol) :
    GraphRow.pass B t i x = (localQuery B t i).check x := by
  let p := Compare.pins Table.Symbol B.tests N t Iterate.binary
  exact congrFun (answer (graph B t) p (edge B t i).1 (edge B t i).2) x

theorem loc (j : Fin 4) :
    let v := Number.node B.tests N
    let w := Number.tests B.tests N t
    let e := (edge B t i).1
    (GraphRow.target B t i j).val = key v.size (w.id e).val
      (fun b => (v.id (endpoints (graph B t) e b)).val)
      (GraphRow.reports t) ((localQuery B t i).atBit j) := by
  let p := Compare.pins Table.Symbol B.tests N t Iterate.binary
  exact address (graph B t) p (edge B t i).1 (edge B t i).2
    (Number.node B.tests N) (Number.tests B.tests N t) (GraphRow.reports t) j
end FccHP.Template
