module

public import CubicHP.GluedFaces

/-! A local stream identifies its endpoint by color and the local
    index in that color. No local vertex has over six incidences. -/
@[expose] public section
namespace CubicHP.Patch
variable {p n : ℕ} (S : System p n)

def coord (x : StreamPacket 33 1) : Fin 3 × Fin 12 :=
  match x.2.1,x.1 with
  | none,false => (0,(ac x.2.2.1).1)
  | none,true => (2,(ac x.2.2.1).2)
  | some .AB,false => (0,(ab x.2.2.1).1)
  | some .AB,true => (1,(ab x.2.2.1).2)
  | some .BC,false => (1,(bc x.2.2.1).1)
  | some .BC,true => (2,(bc x.2.2.1).2)

def incidences (a : Fin 3 × Fin 12) := (streams 33 1).filter (fun x => coord x = a)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem six_inc : ∀ c : Fin 3, ∀ v : Fin 12, (incidences (c,v)).card ≤ 6 := by decide

def wrap (t : Fin p) (x : StreamPacket 33 1) : StreamPacket (count p n 27) 1 :=
  (x.1,x.2.1,edge S t x.2.2.1,x.2.2.2)

def vertex (t : Fin p) (a : Fin 3 × Fin 12) : Vertex :=
  if a.1 = 0 then .A (corner S t a.2)
  else if a.1 = 1 then .B (corner S t a.2)
  else .C (corner S t a.2)

variable {S} (C : Covered S)
theorem endpoint (t : Fin p) (x : StreamPacket 33 1) :
    (graph C).vertexAt (wrap S t x) = vertex S t (coord x) := by
  rcases x with ⟨b,s,i,e⟩
  cases b <;> rcases s with _|(_|_) <;>
    simp only [Graph.vertexAt,Graph.endpoint,graph,wrap,ends,coord,
      pair_edge C legal_ac,pair_edge C legal_ab,pair_edge C legal_bc,vertex] <;> rfl

include C in
theorem wraps (x : StreamPacket (count p n 27) 1) :
    ∃ t y, wrap S t y = x := by
  obtain ⟨b,s,e,i⟩ := x
  obtain ⟨t,j,rfl⟩ := edge_cover C e
  exact ⟨t,(b,s,j,i),rfl⟩

end CubicHP.Patch
