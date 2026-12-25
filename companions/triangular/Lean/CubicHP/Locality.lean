module

public import CubicHP.Locations

/-! Uniform max-coordinate bounds for every coding block and for the
    three endpoint comparisons made by the executable decoder. -/
@[expose] public section
namespace CubicHP.Graph
open Spell
variable {g M w : ℕ} (G : Graph g) (name : Vertex → Name M w)
  (pos : 0 < w) (f : Fold (G.word name))

theorem visitNo_near (pos : 0 < w) (s : Option Side) (e : Fin g)
    {L : ℕ} (h : 0 < L) {i j : Fin M} (le : i.val ≤ j.val+L) :
    G.visitNo name s e i.val ≤ G.visitNo name s e j.val + 11*(K w*L) := by
  have bound := Nat.mul_le_mul_left (K w) le
  rw [Nat.mul_add] at bound
  have high := Nat.le_mul_of_pos_right (K w) h
  cases s with
  | some t => simp only [visitNo]; omega
  | none =>
    obtain ⟨x,a,b,_⟩ := G.visits name pos (e,i)
    obtain ⟨y,c,d,_⟩ := G.visits name pos (e,j)
    have low := y.bounds.1
    have up := x.bounds.2
    have ord := x.order
    simp only [visitNo]
    dsimp only at a b c d
    omega

theorem block_radius (s : Option Side) (e : Fin g)
    {L : ℕ} (h : 0 < L) {i j : Fin M} (lo : i.val ≤ j.val+L) (hi : j.val ≤ i.val+L) :
    G.site name pos f (s,e,j) ∈ box (2000*K w*L) (G.site name pos f (s,e,i)) := by
  have range : ∀ q ∈ (G.program name s e).gates, q ≤ 4 := by
    cases s with
    | none => exact (supply_rated _ _).range
    | some t => exact (data_rated _ _ _).range
  have near := (G.packetId_occurs name pos s e i).near (G.packetId_occurs name pos s e j)
    f range (G.visitNo_near name pos s e h lo) (G.visitNo_near name pos s e h hi)
  exact box_mono near (by rw [Nat.mul_assoc 2000]; omega)

theorem first_return (p : Fin g × Fin M) :
    f.pos (G.returnId name pos p) ∈ box (208*K w) (f.pos (G.firstId name pos p)) := by
  obtain ⟨z,_,a,b⟩ := G.visits name pos p
  have := z.bounds
  have := z.order
  have near := (G.firstId_occurs name pos p).near (G.returnId_occurs name pos p) f
    (supply_rated _ _).range (r := 8*K w) (by omega) (by omega)
  exact box_mono near (by omega)

variable {G name pos f} {p u v : Fin g × Fin M}

theorem accepts.near (a : G.accepts name pos f p u v) :
    G.site name pos f (some .AB,u) ∈ box (2000*K w) (G.site name pos f (none,p)) ∧
    G.site name pos f (some .BC,v) ∈ box (2000*K w) (G.site name pos f (some .AB,u)) ∧
    G.site name pos f (some .BC,v) ∈ box (2000*K w) (G.site name pos f (none,p)) := by
  have near := G.first_return name pos f p
  have x := adj_box (adj_symm a.1.1)
  have y := adj_box (adj_symm a.2.1.1)
  have := K_pos w
  exact ⟨box_mono (box_add near x) (by omega),box_mono (box_add (box_symm x) y) (by omega),
    box_mono (box_add near y) (by omega)⟩

end CubicHP.Graph
