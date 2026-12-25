module

public import FccHP.ReadArms

/-! SEVEN Section 1. The signed tag is that of the outgoing arm. -/
@[expose] public section
namespace FccHP
open Letter
variable {w u v : Word} {i j : Idx w} {o n m k r s M q : ℕ}
  {L : Alphabet q k M} {a t : Tag q}

namespace Alphabet

def visit (L : Alphabet q k M) (a : Tag q) : Word :=
  pairs P (L.half a.flip) ++ ([H] ++ pairs H (L.half a))

theorem visit_flip (L : Alphabet q k M) (a : Tag q) :
    L.visit a.flip = (L.visit a).reverse := by
  simp [visit,List.reverse_append,pairs_reverse,Letter.swap]

theorem visit_length (L : Alphabet q k M) (a : Tag q) :
    (L.visit a).length = 2*L.half a.flip+1+2*L.half a := by
  rw [visit,List.length_append,List.length_append,pairs_length,pairs_length]
  simp [Nat.add_assoc]

theorem visit_bound (L : Alphabet q k M) (a : Tag q) : (L.visit a).length ≤ 2*M+1 := by
  rw [visit_length]
  have := L.upper a.label
  have := L.upper a.flip.label
  unfold half
  omega

theorem half_pos (L : Alphabet q k M) (a : Tag q) : 0 < L.half a :=
  Nat.lt_of_lt_of_le (by have := L.large; omega) (L.lower a.label)

theorem visit_pos (L : Alphabet q k M) (a : Tag q) : 0 < (L.visit a).length := by
  rw [visit_length]; omega

end Alphabet

structure VisitAt (w : Word) (L : Alphabet q k M) (o : ℕ) (a : Tag q) : Prop where
  text : Prints w o (L.visit a)
  before : Preceded w o P
  after : Followed w (o+(L.visit a).length) P

theorem Prints.visit_start (h : Prints w o (L.visit a)) : Followed w o P :=
  h.before.first_pair (L.half_pos _)

theorem Prints.visit_end (h : Prints w o (L.visit a)) :
    Preceded w (o+(L.visit a).length) P := by
  have e := h.after.after.last_pair (L.half_pos _)
  rw [pairs_length] at e
  rw [Alphabet.visit_length,← Nat.add_assoc,← Nat.add_assoc]
  exact e

namespace VisitAt
variable (h : VisitAt w L o a)
include h

theorem room : o+2*L.half a.flip+1+2*L.half a ≤ w.length := by
  have e := h.text.room
  rw [Alphabet.visit_length,← Nat.add_assoc,← Nat.add_assoc] at e
  exact e

def mid (h : VisitAt w L o a) : Idx w := ⟨o+2*L.half a.flip,by have := h.room; omega⟩

theorem mid_val : h.mid.val = o+2*L.half a.flip := rfl

theorem read_mid : w.get h.mid = H :=
  h.text.after.before.single (by rw [pairs_length]; rfl)

theorem stripes :
    Stripe w o (L.half a.flip) P ∧ Stripe w (h.mid.val+1) (L.half a) H := by
  have right := h.text.after.after
  rw [pairs_length] at right
  have e := h.after
  rw [Alphabet.visit_length,← Nat.add_assoc,← Nat.add_assoc] at e
  refine ⟨⟨L.half_pos _,h.text.before,h.before,?_⟩,⟨L.half_pos _,right,?_,e⟩⟩
  · intro i eq
    rw [Fin.ext (show i.val = h.mid.val from eq)]
    exact h.read_mid
  · intro i eq
    rw [Fin.ext (show i.val = h.mid.val by omega)]
    exact h.read_mid

end VisitAt
end FccHP
