module

public import FccHP.ProbeChannel

/-! The local word conditions used at cut 1 of a test. The visit
outside a triple is the anchor partner across this particular cut. -/
@[expose] public section
namespace FccHP.Alphabet
variable {w : Word} {q k M h s : ℕ} {L : Alphabet q k M} {tag : ℕ → Tag q}
  {A B C I : Idx w}

/-- I crosses to the first visit A. B and C make the opening turn. -/
def Opening (L : Alphabet q k M) (tag : ℕ → Tag q) (h s : ℕ) (I A B C : Idx w) :=
  Center I ∧ L.Connects I (tag s) A (tag (s+1)).flip ∧
  ∃ r U V W, r < h ∧ L.Excursion tag (s+1) r U V W ∧
    A = U (s+1) ∧ B = V (s+1) ∧ C = W (s+1)

/-- A and B make the closing turn. C crosses to I. -/
def Closing (L : Alphabet q k M) (tag : ℕ → Tag q) (s : ℕ) (A B C I : Idx w) :=
  Center I ∧ L.Connects C (tag s) I (tag (s+1)).flip ∧
  ∃ l U V W, L.Excursion tag l s U V W ∧ A = U s ∧ B = V s ∧ C = W s

theorem Opening.turn (o : L.Opening tag h s I A B C) :
    L.Connects B (tag (s+1)).flip C (tag (s+1)).flip := by
  obtain ⟨_,_,_,_,_,_,_,ex,_,rfl,rfl⟩ := o
  exact ex.start

theorem Closing.turn (c : L.Closing tag s A B C I) : L.Connects A (tag s) B (tag s) := by
  obtain ⟨_,_,_,_,_,_,ex,rfl,rfl,_⟩ := c
  exact ex.close

end FccHP.Alphabet
