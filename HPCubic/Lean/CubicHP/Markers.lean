module

public import CubicHP.Suffix

/-! A scan may change many previous pieces. Only increases of its
marker count are bounded. No monotonicity of the scan is assumed. -/
@[expose] public section
namespace CubicHP.Ratio.Suffix
noncomputable section

/-- A boundary survives to n precisely while the weight has not
dropped strictly below its value. -/
def Survives (p : ℕ → Prop) (r n : ℕ) :=
  r ≤ n ∧ ∀ j, r < j → j ≤ n → weight p r ≤ weight p j

variable {p : ℕ → Prop} {s : ℕ → ℕ} {i j r n N : ℕ}

theorem Piece.survives (a : Piece p i n) : Survives p i n := by
  refine ⟨a.lt.le,fun j l h => ?_⟩
  rcases h.eq_or_lt with rfl|b
  · exact a.valid
  · exact a.valid.trans (a.last j l b).le

theorem survives_step (a : Piece p i n) (l : r < n) :
    Survives p r n ↔ Survives p r i := by
  constructor
  · rintro ⟨_,t⟩
    have h := t n l le_rfl
    have b : r ≤ i := le_of_not_gt fun x => (a.last r x l).not_ge h
    exact ⟨b, fun j x y => t j x (y.trans a.lt.le)⟩
  · rintro ⟨b,t⟩
    have h : weight p r ≤ weight p i := by
      rcases b.eq_or_lt with rfl|e
      · exact le_rfl
      exact t i e le_rfl
    refine ⟨l.le,fun j x y => ?_⟩
    rcases le_or_gt j i with z|z
    · exact t j x z
    exact h.trans (a.survives.2 j z y)

/-- Local obligations for marker counts on the original pieces.
The loan is not counted a second time. -/
structure Scan (p : ℕ → Prop) (N : ℕ) (s : ℕ → ℕ) : Prop where
  input : Balanced p N
  zero : s 0 = 0
  emit : ∀ i n, n ≤ N → Piece p i n →
    s i + 1 ≤ s n ∧ s n ≤ s i + sites p i n ∧ s n ≤ s i + 227

namespace Scan

theorem retains (a : Scan p N s) (h : n ≤ N) :
    s n ≤ tally p n ∧ 5 * tally p n ≤ 5 * s n + 3 * (n - tally p n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases z : n = 0
    · simp [z,a.zero]
    have t := a.input.piece (by omega) h
    have := ih _ t.lt (t.lt.le.trans h)
    have := t.counts
    have := a.emit _ _ h t
    have := delta (p := p) t.lt.le
    have := tally.bound p (prev p n)
    omega

theorem two_fifths (a : Scan p N s) (h : n ≤ N) : 2 * tally p n ≤ 5 * s n := by
  have := a.retains h
  have := a.input n h
  omega

theorem grows (a : Scan p N s) (h : n ≤ N) (l : r < n) (b : Survives p r n) :
    s r + 1 ≤ s n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have t := a.input.piece (by omega) h
    have m := a.emit _ _ h t
    have e := (survives_step t l).mp b
    rcases e.1.eq_or_lt with f|f
    · rw [f]
      exact m.1
    have := ih _ t.lt (t.lt.le.trans h) f e
    omega

theorem single (a : Scan p N s) (h : i < N) (hi : p i) : s (i+1) = s i + 1 := by
  have t := a.input.piece (n := i+1) (Nat.succ_pos i) (show i+1 ≤ N from h)
  have e := t.singleton.mpr hi
  rw [e] at t
  have b := a.emit _ (i+1) h t
  have := delta (p := p) t.lt.le
  omega

theorem increase (a : Scan p N s) (h : i < N) : s (i+1) ≤ s i + 226 := by
  have t := a.input.piece (n := i+1) (Nat.succ_pos i) (show i+1 ≤ N from h)
  by_cases b : p i
  · rw [a.single h b]; omega
  have l : prev p (i+1) < i := by
    have := (t.singleton (j := i)).not.mpr b
    have := t.lt
    omega
  have e : Survives p (prev p (i+1)) i :=
    ⟨l.le, fun j x y => t.survives.2 j x (by omega)⟩
  have := a.grows h.le l e
  have := a.emit _ (i+1) h t
  omega

end Scan
end
end CubicHP.Ratio.Suffix
