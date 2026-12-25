module

public import CubicHP.Visit

/-! Check that the persistent center predicate coincides with the
    middle pass on an actual AC supply strand, even at a defect. -/
@[expose] public section
namespace CubicHP
open Spell

variable {g m B M w : ℕ} {ss pre post : List Strand} {s : Strand} {l r : List ℕ}

def ReturnAt (B : ℕ) (s : Strand) (i : ℕ) :=
  ∃ u t v, Visit B s.gates i u t v ∧
    u.length + t.length < i ∧ i ≤ u.length + 2*t.length + 1

theorem ReturnAt.one {i : ℕ} (h : ReturnAt B s i) : 1 ∈ s.gates := by
  obtain ⟨_,_,_,a,_⟩ := h
  rw [a.full]
  simp [passes]

theorem Graph.return_ac {G : Graph g} {name : Vertex → Name M w} {i : ℕ}
    (h : s ∈ G.strands name) (p : ReturnAt B s i) :
    ∃ e : Fin g, s = supply (name (.A (G.ac e).1)) (name (.C (G.ac e).2)) := by
  have one := p.one
  simp only [strands,List.mem_append,List.mem_ofFn,List.mem_replicate] at h
  rcases h with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨e,rfl⟩)|⟨_,rfl⟩
  · have := data_range _ _ _ 1 one; omega
  · have := data_range _ _ _ 1 one; omega
  · exact ⟨e,rfl⟩
  · obtain ⟨a,ha,eq⟩ := List.mem_map.mp one
    have := gate_width ha
    omega

theorem Roles.returns (h : Roles B ss) (mem : s ∈ ss) (e : s.gates = l++r) :
    ReturnAt B s l.length ↔ (s.white = false ∧ span l % 2 = 1) := by
  have sides : (s.gates.take l.length) = l := by
    rw [e,List.take_append_of_le_length le_rfl,List.take_length]
  constructor
  · intro p
    have one := p.one
    obtain ⟨_,_,_,a,b⟩ := p
    have u := a.parity.mpr b
    rw [sides] at u
    refine ⟨?_,u⟩
    rcases h _ mem with ⟨z,_⟩|⟨z,_⟩|⟨_,z⟩
    · exact z
    · exact z
    · exact (z.no_one one).elim
  · rintro ⟨col,odd⟩
    rcases h _ mem with ⟨_,d⟩|⟨_,d⟩|⟨c,_⟩
    · have even : span l % 2 = 0 := by
        apply even_span
        intro q hq
        have := d q (by rw [e]; exact List.mem_append_left _ hq)
        omega
      omega
    · obtain ⟨u,t,v,a⟩ := d.visit (i := l.length) (by rw [e,List.length_append]; omega)
      exact ⟨u,t,v,a,a.parity.mp (by rwa [sides])⟩
    · rw [col] at c
      contradiction

theorem Spell.Address.is_return {f : Fold (word g m ss)} {i j : Idx (word g m ss)}
    (d : Address g m ss j.val pre s post l r) (h : Roles B ss)
    (mid : Middle j) (bond : Along i j) :
    Center f (f.pos i) ↔ ReturnAt B s l.length := by
  have mem : s ∈ ss := by rw [d.strand]; simp
  rw [center_iff mid bond,d.starts,h.returns mem d.gates]
  have ix := d.index
  unfold Along at bond
  by_cases a : s.white = false
  · have b := h.origin d.strand a g m
    simp only [a,and_true,true_and]
    omega
  · simp [a]

theorem Graph.center_iff_return {G : Graph g} {name : Vertex → Name M w}
    (pos : 0 < w) {f : Fold (G.word name)} {i j : Idx (G.word name)}
    (d : Address g (K w*M) (G.strands name) j.val pre s post l r)
    (mid : Middle j) (bond : Along i j) :
    Center f (f.pos i) ↔
      (∃ e : Fin g, s = supply (name (.A (G.ac e).1)) (name (.C (G.ac e).2))) ∧
      ReturnAt (2*K w) s l.length := by
  refine (d.is_return (f := f) (G.roles name pos) mid bond).trans ?_
  exact ⟨fun p => ⟨Graph.return_ac (G := G) (name := name) (by rw [d.strand]; simp) p,p⟩,
    And.right⟩

end CubicHP
