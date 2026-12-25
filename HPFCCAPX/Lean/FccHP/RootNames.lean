module

public import FccHP.CodeTree

/-! The six groups of graph endpoints provide the roots of
the local code tree. Addresses are translated to literal packet indices. -/
@[expose] public section
namespace FccHP.Tripartite
open Seven Coding
variable {r h g D : ℕ} {V : Type} {G : Tripartite V g} {w : Word} {pos : 0 < r^4}
  {fam : Family (r^4) (packets r h) g} {f : Fold w}
  {gen : Rules r} {root : V → Symbol r h}

def vertex (G : Tripartite V g) (u : Stream g) := G.name (endpoint u (0 : Fin 1))

theorem vertex_eq {p : ℕ} (G : Tripartite V g) (u : Stream g) (j : Fin p) :
    G.name (endpoint u j) = G.vertex u := by
  rcases u with ⟨i|i,b⟩ <;> rfl

def code (gen : Rules r) (root : V → Symbol r h) (v : V) :
    Fin (packets r h) → Bits (r^4) := emit gen h (root v)

def node {p : ℕ} (x : Endpoint g p) := (streamOf x,time x)

def leaf (r h : ℕ) (x : Stream g × Address r h) := endpoint x.1 x.2

theorem leaf_inj : Function.Injective (leaf (g := g) r h) := by
  intro x y eq
  exact (stream_time x.1 x.2).symm.trans
    ((congrArg (fun k => (streamOf k,time k)) eq).trans (stream_time y.1 y.2))

def positions (a : fam.Layout pos w) (f : Fold w) : Positions (Stream g) r h where
  site u z := atSite a f (endpoint u z)
  bit := Prod.snd
  unique := by
    intro i j eq
    apply leaf_inj (r := r) (h := h)
    apply two_endpoints a f
    exact eq
  localize := fun u i j n lo hi => block a f u i j n lo hi

theorem node_name {p : ℕ} (G : Tripartite V g) (x : Endpoint g p) :
    G.vertex (streamOf x) = G.name x := by
  rw [← vertex_eq G (streamOf x) (time x),endpoint_eta]

end FccHP.Tripartite
