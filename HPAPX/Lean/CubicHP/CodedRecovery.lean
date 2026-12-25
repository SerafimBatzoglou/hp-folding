module

public import CubicHP.Chain

/-! Full descent and graph recovery under explicit hypotheses on the
    code, for every unrestricted fold of the single compiled word. -/
@[expose] public section
namespace CubicHP.Code
variable {g w M D Δ : ℕ} {G : Graph g} {name : Vertex → Name M w}

theorem Chain.flags (chain : Chain G w M 1 (2000*K w) D name)
    (pos : 0 < w) (f : Fold (G.word name)) (deg : G.degreeBound Δ) :
    ∃ flags, G.Separates name pos f flags ∧ D * flags.card ≤ 192 * Δ * g * M := by
  obtain ⟨good,sub,sep,loss⟩ := chain.certify name pos f deg (Nat.mul_one M) Nat.one_pos
  refine ⟨streams g M \ good,?_,?_⟩
  · have site (p : StreamPacket g M) :
        refAt G name pos f (Nat.mul_one M) Nat.one_pos p = G.site name pos f p.2 := by
      simp only [refAt,Function.comp_apply,Graph.locate,first_one]
    have clean (p : StreamPacket g M) (hp : p ∉ streams g M \ good) : p ∈ good := by
      by_contra no
      exact hp (Finset.mem_sdiff.mpr ⟨mem_streams _,no⟩)
    intro x y hx hy close eq
    have near := box_mono close (s := 4*(2000*K w)) (by omega)
    rw [← site x,← site y] at near
    exact Prod.mk.inj (sep x (clean x hx) y (clean y hy) near eq)
  · rw [Finset.card_sdiff_of_subset sub]
    refine loss.trans (le_of_eq ?_)
    rw [streams_card,show 192 = 32*6 by rfl]
    ac_rfl

theorem Chain.recovery (chain : Chain G w M 1 (2000*K w) D name)
    (pos : 0 < w) (f : Fold (G.word name)) (deg : G.degreeBound Δ) :
    G.Packing (G.recover name pos f) ∧
    D * (M * (g - (G.recover name pos f).card)) ≤
      D * (10^37 * (K w)^6 * (f.deficit+g)) + 192 * Δ * g * M := by
  obtain ⟨_,sep,small⟩ := chain.flags pos f deg
  obtain ⟨pack,loss⟩ := Graph.recovery sep
  have h := Nat.mul_le_mul_left D loss
  rw [Nat.mul_add] at h
  exact ⟨pack,h.trans (Nat.add_le_add_left small _)⟩

end CubicHP.Code
