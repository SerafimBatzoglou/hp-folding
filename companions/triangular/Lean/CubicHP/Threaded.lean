module

public import CubicHP.ChainWalk
public import CubicHP.Optimum

/-! Isolate the sole remaining geometric input to the forward theorem
    as a routing problem for ordered tips in an exterior box. -/
@[expose] public section
namespace CubicHP.Build
open Letter Spell

theorem wired_fold {g m : ℕ} {S : Set Rail} {ts : List Placed} {ss : List Strand} {J : Route}
    (h : Parked g m S ts) (r : Routing g m ts J) (order : ts.map Placed.source = ss) :
    ∃ f : Fold (word g m ss), ∀ x, (H,x) ∈ contents ts → f.Occupied x := by
  subst ss
  cases ts with
  | nil => exact ⟨line _,by simp [contents]⟩
  | cons t ts =>
    obtain ⟨_,walk⟩ := wire_trace h r
    obtain ⟨f,hf⟩ := trace_fold walk.spells (wire_single h r) walk.unit
    exact ⟨f,fun x m => (hf x).mpr (wire_keeps J t ts m)⟩

def CanRoute (g m : ℕ) :=
  ∀ ts : List Placed, ts.length = 6*g → Parked g m {a | Bound g a} ts → ∃ J, Routing g m ts J

end CubicHP.Build
namespace CubicHP.Graph
open Build
variable {g M w : ℕ} (G : Graph g) (name : Vertex → Name M w)

theorem load_of_routing (pos : 0 < w) {p : Finset (EdgeTriple g)} (pack : G.Packing p)
    (can : CanRoute g (K w*M)) :
    ∃ f : Fold (G.word name), Loaded f p M w := by
  obtain ⟨ts,h,order,cover⟩ := G.placement name pos pack
  have size : ts.length = 6*g := by
    rw [← List.length_map (f := Placed.source),order,G.strands_length]
  obtain ⟨J,r⟩ := can ts size h
  obtain ⟨f,occ⟩ := wired_fold h r order
  exact ⟨f,fun t ht a ha y hy => occ (y,a) (cover _ ht a ha y hy)⟩

theorem forward_of_routing (pos : 0 < w) {p : Finset (EdgeTriple g)} (pack : G.Packing p)
    (can : CanRoute g (K w*M)) :
    ∃ f : Fold (G.word name),
      f.deficit ≤ 100000*((K w*M)*g.sqrt + (g-p.card)*(K w*M) + g) := by
  obtain ⟨f,h⟩ := G.load_of_routing name pos pack can
  exact ⟨f,loaded_deficit pos pack h⟩

end CubicHP.Graph
