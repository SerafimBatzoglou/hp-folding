module

public import CubicHP.Gates

/-! The one-dimensional interval obstruction to false supply mirrors.
    Coordinates are gate indices, not distances in cubic lattice steps. -/
@[expose] public section
namespace CubicHP.Gate

/-- A single-dimer step at one end of a pass. True means passage. -/
def Turn (k : ℕ) (pass : Bool) :=
  ∃ l z, Read k 1 l z ∧ (pass = true ↔ z ≠ 0)

theorem Turn.width {k : ℕ} (h : Turn k true) : k = 1 := by
  obtain ⟨_,_,p,e⟩ := h
  exact ((one p).2.2.resolve_left (e.mp rfl)).1

/-- Index zero is the first turn, with the initial pass moving to the
    right. A pass visiting L triple levels spans L gate-index steps
    between its bounding gates, including when L = 1. -/
structure Window (G : ℤ → ℕ) (L : ℤ) (a b : Bool) : Prop where
  pos : 0 < L
  entry : G (-L) = 2
  first : Turn (G 0) a
  second : Turn (G (if a then L else -L)) b
  exit : G (if a then (if b then 2*L else 0) else (if b then -(2*L) else 0)) = 2
  outward : ∀ t, -L < t → t < 0 → G t ≠ 1
  middle : ∀ t, 0 < t → t < L → G (if a then t else -t) ≠ 1

/-- The forbidden signature with the white pass to the right of gate zero. -/
structure FalsePair (G : ℤ → ℕ) (L : ℤ) : Prop where
  pos : 0 < L
  first : G 0 = 1
  next : G L = 1
  entry : G (-L) = 2
  outward : ∀ t, -L < t → t < 0 → G t ≠ 1
  middle : ∀ t, 0 < t → t < L → G t ≠ 1

variable {G : ℤ → ℕ} {L R : ℤ} {a b : Bool}

theorem Window.classify (h : Window G L a b) :
    (a = false ∧ b = false ∧ G 0 = 2 ∧ G (-L) = 2) ∨
    (a = true ∧ b = true ∧ FalsePair G L) := by
  cases a <;> cases b
  · exact Or.inl ⟨rfl,rfl,h.exit,h.entry⟩
  · have bad : G (-L) = 1 := h.second.width
    have := h.entry
    omega
  · have bad : G 0 = 2 := h.exit
    have := h.first.width
    omega
  · exact Or.inr ⟨rfl,rfl,h.pos,h.first.width,h.second.width,h.entry,h.outward,h.middle⟩

/-- Opposite colors give opposite sides for the white pass. There is no
    common width list, regardless of the relative lengths of the passes. -/
theorem FalsePair.incompatible (p : FalsePair G L) (q : FalsePair (fun t => G (-t)) R) :
    False := by
  have q2 : G R = 2 := by simpa using q.entry
  have q1 : G (-R) = 1 := q.next
  have r := q.pos
  have l := p.pos
  by_cases h : R < L
  · exact p.outward (-R) (by omega) (by omega) q1
  · by_cases e : R = L
    · subst R
      have := p.next
      omega
    · have no := q.outward (-L) (by omega) (by omega)
      exact no (by simpa using p.next)

theorem Window.true_mirrors {c d : Bool} (p : Window G L a b)
    (q : Window (fun t => G (-t)) R c d) :
    a = false ∧ b = false ∧ G 0 = 2 ∧ G (-L) = 2 := by
  rcases p.classify with r|⟨_,_,bad⟩
  · exact r
  rcases q.classify with ⟨_,_,e,_⟩|⟨_,_,bad'⟩
  · have z : G 0 = 2 := by simpa using e
    have := bad.first
    omega
  · exact (bad.incompatible bad').elim

end CubicHP.Gate
