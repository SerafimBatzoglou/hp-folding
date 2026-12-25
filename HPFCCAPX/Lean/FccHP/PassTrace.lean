module

public import FccHP.VisitRow

/-! A chronological pass of an actual word, with both endpoint
tips and an exhaustion property for centers inside its interval. -/
@[expose] public section
namespace FccHP.Alphabet
variable {w : Word} {q k M l r o e i j : ℕ} {L : Alphabet q k M}
  {x y : Idx w} {a b : Tag q} {tag : ℕ → Tag q}

def Port (L : Alphabet q k M) (x : Idx w) (a : Tag q) (i : ℕ) :=
  ∃ t, L.Leg x t a ∧ t.start.val = i

theorem Port.join (h : L.Port x a i) (g : L.Port y b j) (step : i+1 = j ∨ j+1 = i) :
    L.Connects x a y b := by
  obtain ⟨p,u,p₀⟩ := h
  obtain ⟨t,v,t₀⟩ := g
  exact ⟨p,t,u,v,by unfold Along; omega⟩

structure Trace (L : Alphabet q k M) (tag : ℕ → Tag q)
    (l r o e i j : ℕ) (A : ℕ → Idx w) : Prop where
  rows : l < r
  width : o < e
  pass : L.Pass tag l (r-1) A
  atRow : ∀ s, l ≤ s → s < r → L.rows tag w o e s (A s)
  cover : ∀ x : Idx w, o ≤ x.val → x.val < e → Center x →
    ∃ s, l ≤ s ∧ s < r ∧ x = A s
  first : L.Port (A l) (tag l).flip i
  last : L.Port (A (r-1)) (tag (r-1)) j

end FccHP.Alphabet
