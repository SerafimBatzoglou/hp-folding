module

public import FccHP.VisitChecks

/-! Chunks of binary text that can be concatenated without changing
the guard condition of an occurrence. The empty chunk is allowed. -/
@[expose] public section
namespace FccHP
open Letter
variable {w u v : Word} {i j : Idx w} {o n m k r s M q : ℕ}
  {L : Alphabet q k M} {a t : Tag q}

def EndsP (u : Word) : Prop :=
  ∀ {w : Word} {o : ℕ}, Prints w o u → 0 < u.length →
    Followed w o P ∧ Preceded w (o+u.length) P

theorem EndsP.nil : EndsP [] := by
  intro w o h pos
  exact (Nat.not_lt_zero _ pos).elim

theorem EndsP.visit (L : Alphabet q k M) (a : Tag q) : EndsP (L.visit a) :=
  fun h _ => ⟨h.visit_start,h.visit_end⟩

theorem EndsP.append (l : EndsP u) (r : EndsP v) : EndsP (u++v) := by
  intro w o h pos
  rw [List.length_append] at pos ⊢
  constructor
  · by_cases b : 0 < u.length
    · exact (l h.before b).1
    · have e := (r h.after (by omega)).1
      rwa [show o+u.length = o by omega] at e
  · by_cases b : 0 < v.length
    · rw [← Nat.add_assoc]; exact (r h.after b).2
    · rw [show u.length+v.length = u.length by omega]
      exact (l h.before (by omega)).2

structure Enclosed (w : Word) (o : ℕ) (u : Word) : Prop where
  text : Prints w o u
  before : Preceded w o P
  after : Followed w (o+u.length) P

namespace Enclosed
theorem all (w : Word) : Enclosed w 0 w :=
  ⟨Prints.all w,fun _ e => by omega,fun _ e => by omega⟩

theorem left (h : Enclosed w o (u++v)) (r : EndsP v) : Enclosed w o u := by
  refine ⟨h.text.before,h.before,?_⟩
  by_cases b : 0 < v.length
  · exact (r h.text.after b).1
  · have e := h.after
    rwa [List.length_append,show u.length+v.length = u.length by omega] at e

theorem right (h : Enclosed w o (u++v)) (l : EndsP u) : Enclosed w (o+u.length) v := by
  refine ⟨h.text.after,?_,?_⟩
  · by_cases b : 0 < u.length
    · exact (l h.text.before b).2
    · rw [show o+u.length = o by omega]
      exact h.before
  · have e := h.after
    rwa [List.length_append,← Nat.add_assoc] at e

theorem visit (h : Enclosed w o (L.visit a)) : VisitAt w L o a :=
  ⟨h.text,h.before,h.after⟩

end Enclosed
end FccHP
