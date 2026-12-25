module

public import CubicHP.CompleteEdges

/-! One group of six actual strands for each AC index. Which groups
    require occupancy is specified by a given triangle packing. -/
@[expose] public section
namespace CubicHP.Graph
open Build Spell
variable {g M w : ℕ} (G : Graph g) (name : Vertex → Name M w)

def groupSources (t : EdgeTriple g) :=
  [G.dataStrand name .AB t.2.1,G.dataStrand name .BC t.2.2,G.acStrand name t.1] ++
    List.replicate 3 (idle M w)

theorem group_ok (t : EdgeTriple g) :
    ∀ s ∈ [G.dataStrand name .AB t.2.1,G.dataStrand name .BC t.2.2,G.acStrand name t.1],
      Rated (K w*M) s ∧ s.white = false ∧ span s.gates % 2 = 0 := by
  intro s h
  have mem : s ∈ G.strands name ∧ s.white = false := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact ⟨List.mem_of_getElem? (G.data_at name .AB t.2.1),rfl⟩
    · exact ⟨List.mem_of_getElem? (G.data_at name .BC t.2.2),rfl⟩
    · exact ⟨List.mem_of_getElem? (G.ac_at name t.1),rfl⟩
  exact ⟨G.strands_rated name s mem.1,mem.2,strand_even G name s mem.1⟩

theorem group_exists (pos : 0 < w) (t : EdgeTriple g) (want : Prop) (if_used : want → G.triangle t) :
    ∃ ts, Parked g (K w*M) (region t.1) ts ∧ ts.map Placed.source = G.groupSources name t ∧
      (want → Covered ts t.1 M w) := by
  by_cases h : want
  · obtain ⟨u,p,inst,_⟩ := G.cross_walk name pos (if_used h) (base t.1) 0
    exact ⟨_,park_matched inst rfl rfl rfl,full_sources,fun _ => full_covered inst⟩
  · exact ⟨_,park_unmatched t.1 _ _ _ (G.group_ok name t),rfl,fun e => (h e).elim⟩

end CubicHP.Graph
