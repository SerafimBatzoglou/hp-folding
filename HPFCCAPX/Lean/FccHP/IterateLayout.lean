module

public import FccHP.IterateNumber

/-! Explicit vertex, constraint and label numberings for the iterated system. -/
@[expose] public section
namespace FccHP.Iterate
open Expander Mix Power Normalize Compare
variable {V X Y I J A : Type} {m n N t : ℕ}

namespace Number

def symbol : Number Table.Symbol := (fin 4).arr bit
def tags : Number Tags := bool.prod (bool.prod (bool.prod (bool.prod (fin degree))))
def path (t : ℕ) : Number (Path Tags t) := (fin t).arr tags

def node (m N : ℕ) : Number (Node m N) := (fin (Normalize.count m N)).sum (fin N)

def tests (m N t : ℕ) : Number (Tests m N t) :=
  let p := path (2*t)
  let l := fin (2*t-1)
  let start := (fin (Normalize.count m N)).prod p
  let main := ((start.prod l).prod (fin t))
  let marker := (fin N).prod (fin (reps m N))
  main.sum (marker.prod ((fin t).prod (p.prod l)))

def masks (a : Number A) : Number (Table.Masks A) :=
  let v := a.arr bit
  v.prod (v.prod v)

def schedule (a : Number A) : Number (Table.Schedule A A) :=
  (fin 4).prod ((fin 3).prod (a.masks.prod (a.masks.prod ((a.prod a).masks))))

def slot (v : Number V) (i : Number I) (a : Number A) : Number (Table.Slot V I A) :=
  (v.prod (a.arr bit)).sum (i.prod ((a.prod a).arr bit))

def out (v : Number V) (i : Number I) (a : Number A) : Number (Table.Network.Out V I A) :=
  (slot v i a).sum (i.prod a.schedule)

def edges (i : Number I) (a : Number A) : Number (Table.Network.Edges I A) :=
  (i.prod a.schedule).prod (fin 4)

def nodes (m N t : ℕ) : Number (Nodes Table.Symbol m N t) :=
  out (node m N) (tests m N t) (tags.report symbol t)

def arcs (m N t : ℕ) : Number (Arcs Table.Symbol m N t) :=
  edges (tests m N t) (tags.report symbol t)

end Number

def listSymbols := Number.symbol.menu (fun _ => 0)
def binary : Channel Table.Symbol := ⟨fun b _ => b,fun v => v 0,fun _ => rfl⟩

end FccHP.Iterate
