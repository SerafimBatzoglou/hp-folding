module

public import CubicHP.Tile

/-! Each side neighbor belongs to one of the nine nearby tiles.
    The finite check is on displacements in the transverse plane. -/
@[expose] public section
namespace CubicHP.Build

def steps : Finset Rail := {(1,0),(-1,0),(0,1),(0,-1)}
def moves : List Rail :=
  [(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)]
def shift (e : Rail) : Rail := (2*(e.1+e.2),2*(e.1-e.2))

theorem nearby : ∀ a ∈ offsets, ∀ t ∈ steps, ∃ e ∈ moves, a+t ∈ tile (shift e) := by decide

theorem stride : ∀ e ∈ moves, -1 ≤ e.1 ∧ e.1 ≤ 1 ∧ -1 ≤ e.2 ∧ e.2 ≤ 1 := by decide

theorem at_step {a c : Rail} : alongX a c ↔ c-a ∈ steps := by
  simp [alongX,Adj,Prod.mk_sub_mk,dirs,steps]

theorem move_tile {p : ℕ × ℕ} {n : ℕ} {e : Rail}
    (i : 1 ≤ p.1 ∧ p.1 ≤ n) (j : 1 ≤ p.2 ∧ p.2 ≤ n) (m : e ∈ moves) :
    ∃ q : ℕ × ℕ, q.1 < n+2 ∧ q.2 < n+2 ∧ center n q = center n p + shift e := by
  have := stride _ m
  refine ⟨(((p.1 : ℤ)+e.1).toNat,((p.2 : ℤ)+e.2).toNat),?_,?_,?_⟩
  · dsimp only; omega
  · dsimp only; omega
  · simp only [center,shift,Prod.mk_add_mk,Prod.mk.injEq]
    omega

theorem neighbor {p : ℕ × ℕ} {n : ℕ} {a c : Rail}
    (i : 1 ≤ p.1 ∧ p.1 ≤ n) (j : 1 ≤ p.2 ∧ p.2 ≤ n)
    (m : a ∈ tile (center n p)) (side : alongX a c) :
    ∃ q : ℕ × ℕ, q.1 < n+2 ∧ q.2 < n+2 ∧ c ∈ tile (center n q) := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
  obtain ⟨e,me,h⟩ := nearby v hv _ (at_step.mp side)
  obtain ⟨q,u,w,eq⟩ := move_tile i j me
  obtain ⟨d,hd,ed⟩ := List.mem_map.mp h
  refine ⟨q,u,w,List.mem_map.mpr ⟨d,hd,?_⟩⟩
  rw [eq,add_assoc,ed]
  abel

end CubicHP.Build
