module

public import FccHP.ThresholdLadder

/-! Rational order isomorphisms by matching breakpoint sequences and using slope one above them. -/
@[expose] public section
namespace FccHP.Threshold
open Verifier Protect
variable {X : Type} {k n i j x y z V : ℕ} {R A : ℚ}

variable {a b c d u v : ℚ}

namespace Ladder
variable (s t : Ladder)

def part (i : ℕ) := line (s.edge (i+1)) (s.edge i) (t.edge (i+1)) (t.edge i)

def convert (u : ℚ) :=
  if u ≤ s.edge 0 then s.part t (s.search u u.den) u else t.edge 0 + (u - s.edge 0)

theorem low (h : s.band u i) : s.convert t u = s.part t i u := by
  have q := h.2.trans (s.down.antitone (Nat.zero_le _))
  simp [convert,q,s.index h]

theorem high (h : s.edge 0 < u) : s.convert t u = t.edge 0 + (u - s.edge 0) := by
  simp [convert,h.not_ge]

theorem rising (h : s.edge 0 < u) : t.edge 0 < s.convert t u := by
  rw [s.high t h]
  linarith

theorem matching (h : s.band u i) : t.band (s.convert t u) i := by
  rw [s.low t h]
  exact within (s.down (Nat.lt_succ_self i)) (t.down (Nat.lt_succ_self i)) h.1 h.2

theorem positive (p : 0 < u) : 0 < s.convert t u := by
  rcases le_or_gt u (s.edge 0) with a|a
  · exact (t.pos _).trans (s.matching t (s.locate p a)).1
  exact (t.pos _).trans (s.rising t a)

theorem back (p : 0 < u) : t.convert s (s.convert t u) = u := by
  rcases le_or_gt u (s.edge 0) with a|a
  · have h := s.locate p a
    rw [t.low s (s.matching t h),s.low t h]
    exact inverse (s.down (Nat.lt_succ_self _)) (t.down (Nat.lt_succ_self _)) _
  rw [t.high s (s.rising t a),s.high t a]
  ring

theorem strict (p : 0 < u) (lt : u < v) : s.convert t u < s.convert t v := by
  rcases le_or_gt u (s.edge 0) with a|a
  · have f := s.locate p a
    have g := s.matching t f
    rcases le_or_gt v (s.edge 0) with b|b
    · have z := s.locate (p.trans lt) b
      rcases (s.order f z lt.le).eq_or_lt with h|h
      · rw [s.low t f,s.low t z,h]
        exact line_strict (s.down (Nat.lt_succ_self _)) (t.down (Nat.lt_succ_self _)) lt
      exact (g.2.trans (t.down.antitone h)).trans_lt (s.matching t z).1
    exact (g.2.trans (t.down.antitone (Nat.zero_le _))).trans_lt (s.rising t b)
  rw [s.high t a,s.high t (a.trans lt)]
  linarith

end Ladder
end FccHP.Threshold
