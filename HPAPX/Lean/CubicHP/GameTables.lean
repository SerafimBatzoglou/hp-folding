module

public import CubicHP.TableNumbering

/-! The actual ten addresses and predicate for an arbitrary family of binary relations. -/
@[expose] public section
namespace CubicHP.LongCode

open Amplify

/-- Two-query constraints. Each index carries both endpoints and a relation. -/
structure Game (V I B : Type) where
  src : I → V
  dst : I → V
  rel : I → Word (Pair B)

namespace Game
variable {V I B : Type} (G : Game V I B)
def Valid (x : V → B) := ∀ i, G.rel i (x (G.src i),x (G.dst i)) = 1
def error [Fintype I] (x : V → B) :=
  Mix.mean fun i => cost (G.rel i (x (G.src i),x (G.dst i))) 1

abbrev Cell (V I B : Type) := (V × Word B) ⊕ (I × Word (Pair B))

def address (i : I) (s : Seed B) : Fin 10 → Cell V I B :=
  let (a,b,c,p) := s
  ![.inr (i,a),.inr (i,b),.inr (i,a+b),.inr (i,c),.inr (i,c+a*b),
    .inr (i,c+G.rel i),.inr (i,c+p ∘ Prod.fst),.inr (i,c+p ∘ Prod.snd),
    .inl (G.src i,p),.inl (G.dst i,p)]

def judge (x : Fin 10 → Bit) : Bool :=
  decide (x 0+x 1=x 2 ∧ x 4+x 3=x 0*x 1 ∧ x 5+x 3=1 ∧ x 6+x 3=x 8 ∧ x 7+x 3=x 9)

def seeds (b : Numbering B) : Numbering (Seed B) :=
  let e := (b.pair b).words
  e.pair (e.pair (e.pair b.words))

variable (v : Numbering V) (i : Numbering I) (b : Numbering B)

def cells : Numbering (Cell V I B) :=
  (v.pair b.words).either (i.pair (b.pair b).words)

def rows : Numbering (I × Seed B) := i.pair (seeds b)

def tests : Constraint.Tests (rows i b).n (cells v i b).n 10 where
  address j k := let t := (rows i b).idx.symm j
                 (cells v i b).idx (G.address t.1 t.2 k)
  accepts _ x := judge (Numbering.bit.idx.symm ∘ x)

abbrev Data := Clause.Assignment (cells v i b).n

def lookup (y : Data v i b) (k : Cell V I B) := Numbering.bit.idx.symm (y ((cells v i b).idx k))
def vertex (y : Data v i b) (u : V) : Proof B := fun p => lookup v i b y (.inl (u,p))
def edge (y : Data v i b) (e : I) : Proof (Pair B) := fun p => lookup v i b y (.inr (e,p))

theorem lookup_test (y : Data v i b) (e : I) (s : Seed B) :
    let j := (rows i b).idx (e,s)
    (G.tests v i b).accepts j (Constraint.read (G.tests v i b) y j) =
      check (G.rel e) (edge v i b y e) (vertex v i b y (G.src e)) (vertex v i b y (G.dst e)) s := by
  unfold Constraint.read
  simp only [tests,Equiv.symm_apply_apply]
  rfl

end Game

end CubicHP.LongCode
