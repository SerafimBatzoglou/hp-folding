module

public import CubicHP.SplitGate

/-! A data reader fixes one graph edge and one word orientation.
    Its current level and physical lane may change at each step. -/
@[expose] public section
namespace CubicHP
open Spell Fold
variable {g M w : ℕ}

structure Reader (g : ℕ) where
  side : Side
  edge : Fin g
  rev : Bool

namespace Graph
variable {G : Graph g} {name : Vertex → Name M w} {e : Fin g}
  {f : Fold (G.word name)} {j u i k : Idx (G.word name)}
  {t v : Site} {a : Gate} {l b q : ℕ} {r : Reader g}

def source (G : Graph g) (name : Vertex → Name M w) (r : Reader g) :=
  G.dataStrand name r.side r.edge

structure Ride (G : Graph g) (name : Vertex → Name M w) (f : Fold (G.word name))
    (j : Idx (G.word name)) (r : Reader g) (b : ℕ) (i : Idx (G.word name)) : Prop where
  occ : Occurs i (dataIndex r.side r.edge) (G.source name r) b
  seat : ∃ t, Seat f j i r.rev t

theorem Ride.data (h : G.Ride name f j r b i) : G.IsData name i :=
  ⟨r.side,r.edge,b,h.occ⟩

theorem Ride.adj (h : G.Ride name f j r b i) : Adj (f.pos i) (f.pos j) := by
  obtain ⟨_,p⟩ := h.seat
  exact p.adj

theorem Station.ready (node : G.Station name f e l j) : f.Ready 81 (f.pos j) := by
  obtain ⟨_,_,_,_,p,_⟩ := node
  exact p.clear.ready.weaken

theorem Station.readers (node : G.Station name f e l j) (pos : 0 < w) :
    ∃ r s b c i k, G.Ride name f j r b i ∧ G.Ride name f j s c k ∧ i ≠ k := by
  obtain ⟨z,_,x,y,frame,_,i,k,ne,eq,⟨side,edge,b,h⟩,⟨side',edge',c,h'⟩⟩ := node
  have mem : i ∈ vacant f x j y := by rw [eq]; exact Finset.mem_insert_self ..
  have mem' : k ∈ vacant f x j y := by
    rw [eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have atLeaf := fun l (a : l ∈ vacant f x j y) =>
    frame.seat (G.roles name pos) (Finset.mem_filter.mpr (mem_vacant.mp a).2.2)
  obtain ⟨d,t,p⟩ := atLeaf _ mem
  obtain ⟨d',v,p'⟩ := atLeaf _ mem'
  exact ⟨⟨side,edge,d⟩,⟨side',edge',d'⟩,b,c,i,k,⟨h,t,p⟩,⟨h',v,p'⟩,ne⟩

def Reads (G : Graph g) (name : Vertex → Name M w) (r : Reader g) (b q : ℕ) :=
  (G.source name r).gates[gateIndex r.rev b]? = some q

structure Trip (G : Graph g) (name : Vertex → Name M w) (f : Fold (G.word name))
    (r : Reader g) (b : ℕ) (i k : Idx (G.word name)) (q : ℕ) : Prop where
  pos : 0 < b
  occ : Occurs k (dataIndex r.side r.edge) (G.source name r) (ahead r.rev b)
  read : G.Reads name r b q
  ready : f.Ready 53 (f.pos k)
  transit : Transit f (port f i r.rev) q (port f k (!r.rev))

theorem Ride.travel (x : G.Ride name f j r b i) (node : G.Station name f e l j) :
    ∃ k q, G.Trip name f r b i k q := by
  have range : ∀ q ∈ (G.source name r).gates, q ≤ 4 := (data_rated _ _ _).range
  obtain ⟨lo,k,q,h,read,ready,go⟩ :=
    x.occ.travel (node.ready.near (adj_box (adj_symm x.adj))) range r.rev
  exact ⟨k,q,lo,h,read,ready,go⟩

theorem Trip.no_turn (h : G.Trip name f r b i k q) : q ≠ 1 := by
  have mem : q ∈ (G.source name r).gates := List.mem_of_getElem? h.read
  have := data_range _ _ _ q mem
  omega

end Graph
end CubicHP
