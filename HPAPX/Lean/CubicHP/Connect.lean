module

public import CubicHP.Bar

/-! A bridge excludes its two endpoints. This works for straight
    passes, a lateral reversal, an active switch and long joins. -/
@[expose] public section
namespace CubicHP.Build
open Spell

def Connect (p : Piece) (w : Word) (a b : Site) :=
  ∃ u v, Trace p w u v ∧ Adj a u ∧ Adj v b

variable {p r t : Piece} {w v z : Word} {a b c d : Site}

theorem Trace.bridge (left : Trace p w a b) (mid : Connect r v b c) (right : Trace t z c d) :
    Trace (p ++ r ++ t) (w ++ v ++ z) a d := by
  obtain ⟨_,_,s,e,f⟩ := mid
  exact (left.append s e).append right f

theorem Trace.fuse {l u : List ℕ} {q : ℕ}
    (left : Trace p (core l) a b) (mid : Connect r (gap q) b c) (right : Trace t (core u) c d) :
    Trace (p ++ r ++ t) (core (l ++ q::u)) a d := by
  rw [core_join]
  exact left.bridge mid right

def finish (x : ℤ) (l : List ℕ) := x + (span l : ℤ) + 2

theorem bar_core (x : ℤ) (a : Rail) (l : List ℕ) :
    Trace (bar x a (core l)) (core l) (x,a) (finish x l,a) := by
  apply (bar_trace x a (w := core l) (by rw [core_length]; omega)).change rfl rfl
  exact Prod.ext (by dsimp [finish]; rw [core_length]; omega) rfl

def straight (x : ℤ) (a : Rail) (q : ℕ) := bar (x+1) a (gap q)

theorem straight_connect (x : ℤ) (a : Rail) (q : ℕ) :
    Connect (straight x a q) (gap q) (x,a) (x+4+5*(q : ℤ),a) := by
  refine ⟨_,_,bar_trace (x+1) a (w := gap q) (by rw [gap_length]; omega),ahead x a,?_⟩
  rw [show x+4+5*(q : ℤ) = x+1+(gap q).length-1+1 by rw [gap_length]; omega]
  exact ahead _ _

end CubicHP.Build
