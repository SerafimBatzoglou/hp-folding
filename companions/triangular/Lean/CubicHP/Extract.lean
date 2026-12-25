module

public import CubicHP.PacketId

/-! A finite decoder of packet comparisons. It inspects names and
    coordinates, without testing cleanliness or computing any optimum. -/
@[expose] public section
namespace CubicHP

def packetList (g M : ℕ) := (List.finRange g).product (List.finRange M)

theorem in_packetList {g M : ℕ} (p : Fin g × Fin M) : p ∈ packetList g M := by
  obtain ⟨e,i⟩ := p
  exact List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩

namespace Graph
open Spell
variable {g M w : ℕ} (G : Graph g) (name : Vertex → Name M w)
  (pos : 0 < w) (f : Fold (G.word name))

def touches (pos : 0 < w) (f : Fold (G.word name)) (p : Fin g × Fin M) (side : Side)
    (d : Fin g × Fin M) :=
  Adj (f.pos (G.dataId name side d)) (f.pos (G.returnId name pos p))

def binds (pos : 0 < w) (f : Fold (G.word name)) (p : Fin g × Fin M) (side : Side)
    (d : Fin g × Fin M) :=
  G.touches name pos f p side d ∧
    ∀ e : Fin g, ∀ i : Fin M, G.touches name pos f (e,i) side d → (e,i) = p

def accepts (pos : 0 < w) (f : Fold (G.word name)) (p u v : Fin g × Fin M) :=
  G.binds name pos f p .AB u ∧ G.binds name pos f p .BC v ∧
    name (.A (G.ab u.1).1) u.2 = name (.A (G.ac p.1).1) p.2 ∧
    name (.B (G.ab u.1).2) u.2 = name (.B (G.bc v.1).1) v.2 ∧
    name (.C (G.bc v.1).2) v.2 = name (.C (G.ac p.1).2) p.2

instance acceptsDecidable (pos : 0 < w) (f : Fold (G.word name)) (p u v : Fin g × Fin M) :
    Decidable (G.accepts name pos f p u v) := by
  unfold accepts binds touches Adj
  infer_instance

def extract (pos : 0 < w) (f : Fold (G.word name)) (p : Fin g × Fin M) :=
  ((packetList g M).product (packetList g M)).find? fun d =>
    decide (G.accepts name pos f p d.1 d.2)

variable {G name pos f} {p q u v x y : Fin g × Fin M} {side : Side}

theorem extract_ok (h : G.extract name pos f p = some (u,v)) :
    G.accepts name pos f p u v := by
  unfold extract at h
  have ok := List.find?_some h
  exact of_decide_eq_true ok

theorem binds.unique (a : G.binds name pos f p side u)
    (b : G.binds name pos f q side u) : p = q := b.2 p.1 p.2 a.1

theorem extract_unique (a : G.extract name pos f p = some (u,v))
    (b : G.extract name pos f q = some (x,y)) (same : u = x ∨ v = y) : p = q := by
  rcases same with rfl|rfl
  · exact (extract_ok a).1.unique (extract_ok b).1
  · exact (extract_ok a).2.1.unique (extract_ok b).2.1

theorem UsesStart.binds (a : G.UsesStart name f p side u) (pos : 0 < w) :
    G.binds name pos f p side u := by
  obtain ⟨j,i,r,c,d,adj⟩ := a
  obtain rfl := r.id pos
  obtain rfl := d.id
  refine ⟨adj,?_⟩
  intro e t other
  have k := G.returnId_ref name pos (e,t)
  have out : G.dataId name side u ∉ overlap f :=
    fun h => c.single _ h (adj_box (adj_symm adj))
  have eq := owner_unique d.leaf out (mem_owners.mpr ⟨k.hub pos,other⟩)
    (mem_owners.mpr ⟨r.hub pos,adj⟩)
  exact k.unique (eq.symm ▸ r)

theorem Comparison.accepts (h : G.Comparison name f p u v) (pos : 0 < w) :
    G.accepts name pos f p u v :=
  ⟨h.ab_start.binds pos,h.bc_start.binds pos,h.agreeA,h.agreeB,h.agreeC⟩

theorem Comparison.found (h : G.Comparison name f p u v) (pos : 0 < w) :
    (G.extract name pos f p).isSome = true := by
  rw [extract,List.find?_isSome]
  exact ⟨(u,v),List.mem_product.mpr ⟨in_packetList _,in_packetList _⟩,
    decide_eq_true (h.accepts pos)⟩

end Graph
end CubicHP
