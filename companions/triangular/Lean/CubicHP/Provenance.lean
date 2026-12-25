module

public import CubicHP.FourLeaves

/-! No pinning, external label or distinct name assumption. A position
    in either remaining lane must belong to an actual data occurrence. -/
@[expose] public section
namespace CubicHP.Graph
open Spell
variable {g M w n d : ℕ} {G : Graph g} {name : Vertex → Name M w} {s : Strand}
  {e : Fin g} {z : G.SupplyRow name e} {f : Fold (G.word name)}
  {i j k x : Idx (G.word name)}

theorem black_strand (h : (G.strands name)[n]? = some s) (b : s.white = false) :
    (∃ t u, n = dataIndex t u ∧ s = G.dataStrand name t u) ∨
    ∃ u, s = G.acStrand name u := by
  by_cases low : n < g
  · exact .inl ⟨.AB,⟨n,low⟩,rfl,Option.some.inj (h.symm.trans (G.data_at name .AB ⟨n,low⟩))⟩
  by_cases mid : n < 2*g
  · let u : Fin g := ⟨n-g,by omega⟩
    have eq : n = dataIndex .BC u := by simp only [dataIndex,u]; omega
    rw [eq] at h
    exact .inl ⟨.BC,u,eq,Option.some.inj (h.symm.trans (G.data_at name .BC u))⟩
  right
  rw [strands,List.append_assoc,List.getElem?_append_right
    (by simp only [List.length_ofFn,List.length_append]; omega)] at h
  rcases List.mem_append.mp (List.mem_of_getElem? h) with r|r
  · obtain ⟨u,eq⟩ := List.mem_ofFn.mp r
    exact ⟨u,eq.symm⟩
  · rw [(List.mem_replicate.mp r).2] at b
    contradiction

def IsData (G : Graph g) (name : Vertex → Name M w) (x : Idx (G.word name)) :=
  ∃ t u a, Occurs x (dataIndex t u) (G.dataStrand name t u) a

theorem remaining_data (pos : 0 < w) (p : z.Frame f n i j k)
    (c : Clear f (210*(2*K w)+202) (f.pos j)) (v : x ∈ vacant f i j k) :
    G.IsData name x := by
  obtain ⟨xk,xi,leaf,adj⟩ := mem_vacant.mp v
  obtain ⟨r,s,l,a,b⟩ := leaf_occurs leaf
  rcases black_strand (G := G) (name := name) a.lookup.1 b with
      ⟨t,u,rfl,rfl⟩|⟨u,rfl⟩
  · exact ⟨t,u,l,a⟩
  · have lay : Layout (2*K w) (G.plan name u) (G.acStrand name u).gates :=
      supply_layout _ _ pos
    have range : ∀ t ∈ (G.acStrand name u).gates, t ≤ 4 := (supply_rated _ _).range
    exact ((p.exclude (G.roles name pos) c leaf adj a lay range).elim xi xk).elim

theorem two_data (pos : 0 < w) (p : z.Frame f n i j k)
    (c : Clear f (210*(2*K w)+202) (f.pos j)) :
    ∃ x y, x ≠ y ∧ vacant f i j k = {x,y} ∧ G.IsData name x ∧ G.IsData name y := by
  obtain ⟨x,y,ne,eq⟩ := Finset.card_eq_two.mp (p.two (G.roles name pos))
  exact ⟨x,y,ne,eq,remaining_data pos p c (by rw [eq]; exact Finset.mem_insert_self ..),
    remaining_data pos p c (by rw [eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

end CubicHP.Graph
