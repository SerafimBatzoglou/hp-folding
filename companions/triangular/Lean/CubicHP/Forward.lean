module

public import CubicHP.LinkClear

/-! Unconditional forward direction for the compiler. It works with
    any names, independent of the decoder's coding properties. -/
@[expose] public section
namespace CubicHP.Build

theorem canRoute (g m : ℕ) : CanRoute g m := by
  intro ts n h
  refine ⟨Exterior.join g m ts,?_,?_,?_,?_⟩
  · exact fun t a u b => Exterior.link n (h.legal t a) (h.legal u b)
  · exact fun t a u b => (Exterior.paired n (h.legal t a) (h.legal u b)).single
  · exact fun _ a _ b _ c _ i _ j => Exterior.away n h a b c i j
  · exact fun _ a _ b _ c _ d ac bd _ i _ j => Exterior.apart n h a b c d ac bd i j

end CubicHP.Build
namespace CubicHP.Graph

theorem forward {g M w : ℕ} (G : Graph g) (name : Vertex → Name M w)
    (pos : 0 < w) {p : Finset (EdgeTriple g)} (pack : G.Packing p) :
    ∃ f : Fold (G.word name),
      f.deficit ≤ 100000*((K w*M)*g.sqrt + (g-p.card)*(K w*M) + g) :=
  G.forward_of_routing name pos pack (Build.canRoute _ _)

end CubicHP.Graph
