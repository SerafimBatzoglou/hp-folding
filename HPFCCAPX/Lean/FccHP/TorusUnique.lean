module

public import FccHP.TorusTriangles

/-! Uniqueness of the gadget and the elementary face.
Projection already distinguishes the two face classes. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}
variable {n m : ℕ} {M : Scheme n m} {i j : Fin m}
  {a b c : Node n m} {e : Arc n m}
variable {F H : Face n m}

theorem in_lower :
    arc M i p s ∈ lower M j q ↔ p = q ∧ arc M i p s = arc M j p s := by
  rw [mem_lower]
  constructor
  · rintro ⟨t,e⟩
    obtain ⟨rfl,rfl⟩ := arc_coords e
    exact ⟨rfl,e⟩
  · rintro ⟨rfl,e⟩
    exact ⟨s,e⟩

theorem in_upper :
    arc M i p s ∈ upper M j q ↔ across p s = q ∧ arc M i p s = arc M j p s := by
  rw [mem_upper]
  constructor
  · rintro ⟨t,e⟩
    obtain ⟨rfl,rfl⟩ := arc_coords e
    exact ⟨across_opposite _ _,e⟩
  · rintro ⟨rfl,e⟩
    exact ⟨s,by rw [opposite_across];exact e⟩

theorem live_side (a : down p) : ∃ t, up (across p t) := by
  by_cases u : up p
  · exact ⟨0,u⟩
  by_cases v : up (east p)
  · exact ⟨1,v⟩
  refine ⟨2,?_⟩
  change up (north p)
  simp only [up,down,east,north,succ] at *
  omega

theorem lower_unique (h : down p) (e : lower M i p = lower M j q) : i = j ∧ p = q := by
  obtain ⟨t,m⟩ := live_side h
  have l : arc M i p t ∈ lower M j q := e ▸ (mem_lower.mpr ⟨t,rfl⟩)
  obtain ⟨a,b⟩ := in_lower.mp l
  exact ⟨arc_private h m b,a⟩

theorem upper_unique (h : up p) (e : upper M i p = upper M j q) : i = j ∧ p = q := by
  have l : arc M i p 0 ∈ upper M j q := by rw [← e]; exact in_upper.mpr ⟨rfl,rfl⟩
  obtain ⟨a,b⟩ := in_upper.mp l
  exact ⟨arc_private (s := 0) (adj_alive h).1 h b,a⟩

theorem different (M : Scheme n m) (i j : Fin m) (p q : Point) :
    lower M i p ≠ upper M j q := by
  intro e
  have h (s : Side) : across p s = q := (in_upper.mp
    (show arc M i p s ∈ upper M j q by rw [← e]; exact mem_lower.mpr ⟨s,rfl⟩)).1
  have a : p = q := h 0
  have b : east p = q := h 1
  subst q
  simp only [east,succ,Prod.ext_iff,Fin.ext_iff] at b
  omega

end FccHP.Torus
