module

public import CubicHP.StackAmplified

/-! Polynomial unary logarithms and padding to the least covering power in any radix above one. -/
@[expose] public section
namespace CubicHP.Machine.Stack

variable {U R : Type} {k : U → R} {x : U → Tape} {d n m : U → ℕ}

theorem Count.quotPower (a : Count k x n) (b : Count k x d) (e : Count k x m)
    (p : ∀ u, 0 < d u) : Count k x (fun u => n u / d u ^ m u) := by
  let s := fun u (i : ℕ) => unary (n u / d u ^ i)
  apply Fast.fold (a := s) e
  · exact a.congr fun _ => by simp
  · exact a.bound.range fun _ _ _ => Nat.div_le_self ..
  · have c : Count _ _ (fun v : Visit m => n v.1 / d v.1 ^ v.2.val) :=
      Advance.state k x m s
    apply (c.div (b.atStep (s := s) m) (fun _ => p _)).congr
    intro v
    rw [Nat.div_div_eq_div_mul, pow_succ]

theorem Count.logUp (a : Count k x n) (b : Count k x d) (p : ∀ u, 1 < d u) :
    Count k x (fun u => Nat.clog (d u) (n u)) := by
  have t := (a.pred.onSeek n).quotPower (b.onSeek n) (Count.index k x n).pred
    (fun v => Nat.zero_lt_of_lt (p v.1))
  apply (a.greatest (fun u i => 0 < (n u-1) / d u ^ (i-1)) t.pos).congr
  intro u
  have hit (i : ℕ) (h : 0 < i) :
      0 < (n u-1) / d u ^ (i-1) ↔ i ≤ Nat.clog (d u) (n u) := by
    have dp := Nat.pow_pos (Nat.zero_lt_of_lt (p u)) (n := i-1)
    rw [show 0 < (n u-1) / d u ^ (i-1) ↔ 1 ≤ (n u-1) / d u ^ (i-1) from Iff.rfl,
      Nat.le_div_iff_mul_le dp,one_mul]
    have := Nat.lt_clog_iff_pow_lt (p u) (x := n u) (y := i-1)
    omega
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨?_,fun ne => (hit _ (Nat.pos_of_ne_zero ne)).mpr le_rfl,?_⟩
  · exact Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_left (p u) _))
  · intro i hi _ e
    exact Nat.not_le_of_gt hi ((hit i (by omega)).mp e)

theorem Count.cover (a : Count k x n) (b : Count k x d)
    (p : ∀ u, 1 < d u) (q : ∀ u, 0 < n u) :
    Count k x (fun u => d u ^ Nat.clog (d u) (n u)) := by
  apply Scale.powers b (a.logUp b p) (fun u => Nat.zero_lt_of_lt (p u))
  intro r
  obtain ⟨P,h⟩ := (b.mul a).bound r
  exact ⟨P,fun u e => (Mix.upper (p u) (q u)).trans (h u e)⟩

end CubicHP.Machine.Stack
