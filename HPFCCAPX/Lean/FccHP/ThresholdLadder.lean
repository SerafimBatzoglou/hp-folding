module

public import FccHP.ThresholdAffine

/-! Decreasing positive breakpoints and a finite index search bounded by the input denominator. -/
@[expose] public section
namespace FccHP.Threshold
open Verifier Protect
variable {X : Type} {k n i j x y z V : ℕ} {R A : ℚ}

variable {a b c d u v : ℚ}

structure Ladder where
  edge : ℕ → ℚ
  pos : ∀ i, 0 < edge i
  down : StrictAnti edge
  bound : ∀ i, edge (i+1) ≤ small i

theorem tiny (p : 0 < u) : small u.den < u := by
  have hn : 1 ≤ u.num := by
    have z := Rat.num_pos.mpr p
    omega
  have e : 1/(u.den:ℚ) ≤ u := by
    apply le_trans (b := (u.num:ℚ)/u.den)
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg _)
    exact (Rat.num_div_den u).le
  apply lt_of_lt_of_le _ e
  exact one_div_lt_one_div_of_lt (by exact_mod_cast u.den_pos)
    (by exact_mod_cast Nat.lt_two_pow_self (n := u.den))

namespace Ladder
variable (s : Ladder)

def band (u : ℚ) (i : ℕ) := s.edge (i+1) < u ∧ u ≤ s.edge i

def seek (u : ℚ) : ℕ → ℕ → ℕ
  | 0, i => i
  | n+1, i => if s.edge (i+1) < u then i else seek u n (i+1)

def search (u : ℚ) (n : ℕ) := s.seek u n 0

theorem seek_ok (n i : ℕ) (h : u ≤ s.edge i) (g : s.edge (i+n+1) < u) :
    s.band u (s.seek u n i) := by
  induction n generalizing i with
  | zero => exact ⟨g,h⟩
  | succ n ih =>
    rw [seek]
    split
    · exact ⟨by assumption,h⟩
    apply ih (i+1) (le_of_not_gt (by assumption))
    rwa [show i+1+n+1 = i+(n+1)+1 by omega]

theorem found (h : u ≤ s.edge 0) (n : ℕ) (g : s.edge (n+1) < u) :
    s.band u (s.search u n) :=
  s.seek_ok n 0 h (by simpa using g)

theorem locate (p : 0 < u) (h : u ≤ s.edge 0) :
    s.band u (s.search u u.den) :=
  s.found h _ ((s.bound _).trans_lt (tiny p))

theorem order (p : s.band u i) (q : s.band v j) (lt : u ≤ v) : j ≤ i := by
  by_contra! g
  exact p.1.not_ge ((lt.trans q.2).trans (s.down.antitone g))

theorem index (h : s.band u i) : s.search u u.den = i := by
  have p := s.locate ((s.pos _).trans h.1) (h.2.trans (s.down.antitone (Nat.zero_le _)))
  exact le_antisymm (s.order h p le_rfl) (s.order p h le_rfl)

end Ladder
end FccHP.Threshold
