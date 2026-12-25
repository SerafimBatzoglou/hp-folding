module

public import FccHP.Exchange

/-! A cut-1 word condition. It only has to hold near the reference.
The classification itself uses centers and signed word joins. -/
@[expose] public section
namespace FccHP.Alphabet
variable {w : Word} {q k M h s : ℕ} {L : Alphabet q k M} {a t : ℕ → Tag q}
  {A B C I : Idx w}

theorem Opening.relabel (o : L.Opening a h s I A B C) (lt : s+1 < h)
    (e : ∀ z, z < h → a z = t z) : L.Opening t h s I A B C := by
  obtain ⟨mid,link,r,U,V,W,top,ex,rest⟩ := o
  rw [e s (by omega),e (s+1) lt] at link
  exact ⟨mid,link,r,U,V,W,top,ex.relabel top e,rest⟩

theorem Closing.relabel (c : L.Closing a s A B C I) (lt : s+1 < h)
    (e : ∀ z, z < h → a z = t z) : L.Closing t s A B C I := by
  obtain ⟨mid,link,l,U,V,W,ex,rest⟩ := c
  rw [e s (by omega),e (s+1) lt] at link
  exact ⟨mid,link,l,U,V,W,ex.relabel (by omega) e,rest⟩

end FccHP.Alphabet

namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T h : ℕ} {L : Alphabet q k M}
  {x y X Y v d p z : Site} {a b : Tag q} {i j t : ℤ}
  {A B C D E I J : Idx w} {l r m : ℕ}
  {U V W : ℕ → Idx w} {P : ℕ → f.Post L R T} {s : ℕ}

theorem TurnProbe.pair (probe : f.TurnProbe L b A B C D E)
    (link : L.Connects I a A b) (mid : Center I) :
    Center D ∧ Center E ∧ L.Connects D a E a := by
  obtain ⟨_,_,_,_,_,mc,md,me,other,_,pair,_⟩ := probe
  rw [(other.unique link.symm mc mid).2] at pair
  exact ⟨md,me,pair⟩

theorem Channel.seat_near (g : f.Channel L R T v n h P) (lt : s < h)
    (u : f.Seat v P s m A i) : f.pos A ∈ box (3*M*h+m) (f.pos (P 0).i) := by
  rw [u.site]
  have near := g.near s lt.le
  exact box_add (box_mono near (Nat.mul_le_mul_left _ lt.le)) (zalong g.axis.direction _ u.bound)

/-- The word predicate Q records any extra data the compiler supplies,
for example the donor occurrence and its test. The order of the two
input indices is arbitrary. The conclusion gives Q in word order. -/
def DonorsAt (f : Fold w) (L : Alphabet q k M) (tag : ℕ → Tag q) (h s : ℕ)
    (O I : Idx w) (Q : Idx w → Idx w → Idx w → Idx w → Prop) :=
  ∀ D E : Idx w, Center D → Center E → L.Connects D (tag s) E (tag s) →
    f.pos D ∈ box (3*M*h+(3*h+6)) (f.pos O) →
    f.pos E ∈ box (3*M*h+(3*h+6)) (f.pos O) →
    ∃ J K, J ≠ I ∧ ((L.Closing tag s D E J K ∧ Q D E J K) ∨
      (L.Closing tag s E D J K ∧ Q E D J K))

end FccHP.Fold
