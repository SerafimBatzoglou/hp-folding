module

public import FccHP.TraceOne

/-! Read the emitted text of a forward pass or its flipped reverse
without introducing any independent indices for the two directions. -/
@[expose] public section
namespace FccHP.Alphabet
variable {w : Word} {q k M l r m o e u v i j s a b c d : ℕ} {L : Alphabet q k M}
  {tag : ℕ → Tag q} {A B C : ℕ → Idx w}

variable {xs ys : List (Tag q)}

theorem Render.append (p : L.Render tag l m false xs) (u : L.Render tag m r false ys) :
    L.Render tag l r false (xs++ys) := by
  intro w o h
  rw [strand_append] at h
  obtain ⟨A,left⟩ := p (h.left (L.strand_ends ys))
  obtain ⟨B,right⟩ := u (h.right (L.strand_ends xs))
  simp only [strand_append,List.length_append,← Nat.add_assoc,Bool.false_eq_true,ite_false] at *
  have := left.width
  exact left.join right (.inl ⟨rfl,rfl,rfl⟩) (.inl (by omega))

theorem Render.prepend (p : L.Render tag l m true xs) (u : L.Render tag m r true ys) :
    L.Render tag l r true (ys++xs) := by
  intro w o h
  rw [strand_append] at h
  obtain ⟨B,right⟩ := u (h.left (L.strand_ends xs))
  obtain ⟨A,left⟩ := p (h.right (L.strand_ends ys))
  simp only [strand_append,List.length_append,← Nat.add_assoc,ite_true] at *
  have := right.width
  exact left.join right (.inr ⟨rfl,rfl,rfl⟩) (.inr (by omega))

def listing (tag : ℕ → Tag q) (s n : ℕ) := (List.range' s n).map tag

theorem render_both (L : Alphabet q k M) (tag : ℕ → Tag q) (s n : ℕ) (pos : 0 < n) :
    L.Render tag s (s+n) false (listing tag s n) ∧
    L.Render tag s (s+n) true (backwards (listing tag s n)) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · subst n
      exact ⟨render_one L tag s,render_back L tag s⟩
    obtain ⟨p,u⟩ := ih (s+1) (by omega)
    rw [show s+(n+1) = s+1+n by omega]
    have eq : listing tag s (n+1) = tag s :: listing tag (s+1) n := rfl
    rw [eq]
    refine ⟨Render.append (render_one L tag s) p,?_⟩
    rw [backwards,List.reverse_cons,List.map_append]
    exact Render.prepend (render_back L tag s) u

end FccHP.Alphabet
