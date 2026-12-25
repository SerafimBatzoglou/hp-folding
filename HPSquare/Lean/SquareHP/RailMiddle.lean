module

public import SquareHP.MiddleAnchors

/-! Lower bounds for the whole central arc by counting a possible
    vertical dip twice. No monotonicity is assumed on either axis. -/
@[expose] public section
namespace SquareHP.Wall
variable {S Z d l H N : ℤ} {t : ℕ → ℤ} {v : ℤ → Site}

theorem dip_cost (p x q : Site) :
    S+2*p.2+2*q.2-2*x.2 ≤
      Box.dist p (0,-l) + Box.dist p x + Box.dist x q + Box.dist q (S-l,0) := by
  simp only [Box.dist]
  omega

namespace High
variable (R : High S Z d l H N t v)
include R

theorem central {i : ℤ} (a : t 1 ≤ i) (b : i ≤ t 2) :
    H-146*d ≤ (v i).2 ∧ (v i).2 ≤ H+40*d ∧
      i-H-l-186*d ≤ (v i).1 ∧ (v i).1 ≤ i-H-l+186*d := by
  have m := R.valid 1 (by decide)
  have n := R.valid 2 (by decide)
  have h := R.height 1 (.inl rfl)
  have k := R.height 2 (.inr rfl)
  have u := R.toRail.forward m.1 m.2
  have w := R.toRail.backward n.1 n.2
  have s := R.speed (t 1) i m.1 a (b.trans n.2)
  have g := R.speed i (t 2) (m.1.trans a) b n.2
  have c := dip_cost (S := S) (l := l) (v (t 1)) (v i) (v (t 2))
  have p := (R.toRail.measured (m.1.trans a) (b.trans n.2)).projection
  omega

theorem early (K : Scale S Z d l) {i : ℤ} (a : 0 ≤ i) (b : i ≤ t 1) :
    Box.dist (v i) (0,-l) ≤ 1100*Z := by
  have := K.small
  have := K.positive
  have := R.level
  have m := (R.clock 1 (by decide)).2
  have z : atStation S Z 1 = 900*Z := rfl
  have := R.toRail.forward a (b.trans (R.valid 1 (by decide)).2)
  omega

theorem late (K : Scale S Z d l) {i : ℤ} (a : t 2 ≤ i) (b : i ≤ N) :
    Box.dist (v i) (S-l,0) ≤ 1100*Z := by
  have := K.small
  have := K.positive
  have := R.level
  have m := (R.clock 2 (by decide)).1
  have z : atStation S Z 2 = S-900*Z := rfl
  have := R.toRail.backward ((R.valid 2 (by decide)).1.trans a) b
  omega

theorem station (K : Scale S Z d l) {j : ℕ} (h : Middle j) :
    supDist (v (t j)) (atStation S Z j-l,H) ≤ 100*d := by
  have := K.positive
  have m := R.height j h
  have a := (R.toRail.anchor h.lt).projection
  simp only [supDist]
  omega

end High
end SquareHP.Wall
