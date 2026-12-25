module

public import CubicHP.StackScore

/-! Forward numerical bound for any fold containing the prescribed
    stack on the tiles indexed by the packed AC edges. -/
@[expose] public section
namespace CubicHP
open Build Spell
variable {g M w : ℕ}

def used (p : Finset (EdgeTriple g)) := p.image Prod.fst

def base (e : Fin g) := center (side g) (address e)

def Loaded {v : Word} (f : Fold v) (p : Finset (EdgeTriple g)) (M w : ℕ) :=
  ∀ t ∈ p, ∀ a ∈ tile (base t.1), ∀ y ∈ planes 0 (core (idle M w).gates), f.Occupied (y,a)

theorem Loaded.filled {v : Word} {f : Fold v} {p : Finset (EdgeTriple g)}
    (h : Loaded f p M w) :
    Filled f (side g) ((used p).image address) 0 (idle M w).gates := by
  intro y m a ha
  obtain ⟨q,hq,cell⟩ := in_lanes.mp ha
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
  exact h t ht a cell y m

namespace Graph
variable {G : Graph g} {name : Vertex → Name M w}

theorem Packing.used_card {p : Finset (EdgeTriple g)} (pack : G.Packing p) :
    (used p).card = p.card := Finset.card_image_of_injOn pack.ac

theorem loaded_deficit (pos : 0 < w) {p : Finset (EdgeTriple g)} (pack : G.Packing p)
    {f : Fold (G.word name)} (load : Loaded f p M w) :
    f.deficit ≤ 100000*((K w*M)*g.sqrt + (g-p.card)*(K w*M) + g) := by
  have bound := load.filled.score (t := idle M w) (G.syntax_word name).capped
  rw [idle_length,G.h_exact name pos] at bound
  have budget := bound.trans (Nat.add_le_add_left (graph_mids G name) _)
  have loss := lost_rails (used p)
  rw [pack.used_card] at loss
  exact filled_arithmetic budget loss (idle_rated M w).bounds.2.1 (Nat.sub_le _ _)

end Graph
end CubicHP
