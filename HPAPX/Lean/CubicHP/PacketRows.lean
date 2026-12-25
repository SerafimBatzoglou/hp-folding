module

public import CubicHP.Provenance

/-! Every surviving packet has two distinct data positions at every
    level. The two word trajectories have yet to be followed. -/
@[expose] public section
namespace CubicHP.Graph
open Spell
variable {g M w : ℕ} {G : Graph g} {name : Vertex → Name M w}
  {f : Fold (G.word name)} {p : Fin g × Fin M} {j : Idx (G.word name)}

def AtRow (G : Graph g) (name : Vertex → Name M w) (f : Fold (G.word name))
    (e : Fin g) (z : G.SupplyRow name e) (j : Idx (G.word name)) :=
  ∃ i u k, z.Frame f (2*g+e.val) i u k ∧ f.pos u ∈ box (286*K w) (f.pos j) ∧
    Clear f (210*(2*K w)+202) (f.pos u) ∧
    ∃ x y, x ≠ y ∧ vacant f i u k = {x,y} ∧ G.IsData name x ∧ G.IsData name y

theorem Reference.atRow (pos : 0 < w) (h : G.Reference name p j)
    (c : Clear f (100000*K w) (f.pos j)) (z : G.SupplyRow name p.1)
    (lo : K w*p.2.val ≤ z.level) (hi : z.level ≤ K w*p.2.val+K w) :
    G.AtRow name f p.1 z j := by
  have := K_pos w
  obtain ⟨i,u,k,r,near⟩ := h.frame pos c z lo hi
  have clear : Clear f (210*(2*K w)+202) (f.pos u) := c.near near
  exact ⟨i,u,k,r,near,clear,two_data pos r clear⟩

def PacketRows (G : Graph g) (name : Vertex → Name M w) (f : Fold (G.word name))
    (p : Fin g × Fin M) :=
  interior p.2 ∧ ∃ j, G.Reference name p j ∧ Clear f (100000*K w) (f.pos j) ∧
    ∀ t ≤ K w, ∃ z : G.SupplyRow name p.1, z.level = K w*p.2.val+t ∧ G.AtRow name f p.1 z j

theorem Survives.rows (pos : 0 < w) (h : G.Survives name f p) : G.PacketRows name f p := by
  obtain ⟨j,r,c,next⟩ := h.frames pos
  refine ⟨h.1,j,r,c,?_⟩
  intro t ht
  obtain ⟨z,i,u,k,eq,frame,near⟩ := next t ht
  have := K_pos w
  have clear : Clear f (210*(2*K w)+202) (f.pos u) := c.near near
  exact ⟨z,eq,i,u,k,frame,near,clear,two_data pos frame clear⟩

theorem packet_rows (G : Graph g) (name : Vertex → Name M w) (pos : 0 < w)
    (f : Fold (G.word name)) :
    ∃ bad : Finset (Fin g × Fin M), bad.card ≤ 10^37 * (K w)^6 * (f.deficit+g) ∧
      ∀ p, p ∉ bad → G.PacketRows name f p := by
  obtain ⟨bad,c,h⟩ := G.survival name f pos
  exact ⟨bad,c,fun p hp => (h p hp).rows pos⟩

end CubicHP.Graph
