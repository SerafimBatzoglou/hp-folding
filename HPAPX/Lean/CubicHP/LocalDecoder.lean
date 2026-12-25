module

public import CubicHP.Comparison

/-! The unrestricted backward comparison theorem before outer coding.
    The two assignments on retained AC packets are injections, even
    across different, overlapping decoder neighborhoods. -/
@[expose] public section
namespace CubicHP.Graph
variable {g M w : ℕ} {G : Graph g} {name : Vertex → Name M w}
  {f : Fold (G.word name)} {p p' u u' v v' : Fin g × Fin M}

theorem Comparison.unique (pos : 0 < w) (a : G.Comparison name f p u v)
    (b : G.Comparison name f p' u' v') (same : u = u' ∨ v = v') : p = p' := by
  rcases same with rfl|rfl
  · exact a.ab_start.unique pos b.ab_start
  · exact a.bc_start.unique pos b.bc_start

theorem Survives.compare (pos : 0 < w) (h : G.Survives name f p) :
    ∃ u v, G.Comparison name f p u v := by
  obtain ⟨_,ref,walk⟩ := h.corridor pos
  exact walk.compare pos ref

/-- Section 6 and the exceptional packet count (2). No vertex coding
    or injectivity of the name assignment is required here. -/
theorem local_decoder (G : Graph g) (name : Vertex → Name M w) (pos : 0 < w)
    (f : Fold (G.word name)) :
    ∃ good : Finset (Fin g × Fin M), g*M ≤ good.card + 10^37 * (K w)^6 * (f.deficit+g) ∧
      ∃ ab bc : Fin g × Fin M → Fin g × Fin M,
        Set.InjOn ab ↑good ∧ Set.InjOn bc ↑good ∧
        ∀ p ∈ good, G.Comparison name f p (ab p) (bc p) := by
  classical
  obtain ⟨bad,cost,rest⟩ := G.survival name f pos
  let good := pairs g M \ bad
  have count := Finset.card_sdiff_add_card_inter (pairs g M) bad
  rw [pairs_card] at count
  have h : ((pairs g M) ∩ bad).card ≤ bad.card := Finset.card_le_card Finset.inter_subset_right
  refine ⟨good,by unfold good; omega,?_⟩
  have exists' (p : Fin g × Fin M) : ∃ u v, p ∈ good → G.Comparison name f p u v := by
    by_cases a : p ∈ good
    · obtain ⟨u,v,k⟩ := (rest p (Finset.mem_sdiff.mp a).2).compare pos
      exact ⟨u,v,fun _ => k⟩
    · exact ⟨p,p,fun t => (a t).elim⟩
  choose ab bc comparisons using exists'
  exact ⟨ab,bc,
    fun p hp q hq e => (comparisons p hp).unique pos (comparisons q hq) (.inl e),
    fun p hp q hq e => (comparisons p hp).unique pos (comparisons q hq) (.inr e),
    comparisons⟩

end CubicHP.Graph
