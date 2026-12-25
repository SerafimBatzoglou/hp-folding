module

public import SquareHP.WallExclusion

/-! A visit to the left of the wall and another above it charge both
    horizontal and vertical variation, in either temporal order. -/
@[expose] public section
namespace SquareHP.Wall

variable {S Z d l H u N : ℤ} {p q : Site} {t : ℕ → ℤ} {v : ℤ → Site}

namespace At
variable (B : At S d l H u p)
include B

theorem projection : p.2 ≤ H+40*d ∧
    u-l-H+p.2-40*d ≤ p.1 ∧ p.1 ≤ u-l+H-p.2+40*d ∧ u-l-H-40*d ≤ p.1 := by
  have a := B.first
  have b := B.last
  simp only [Box.dist] at a b
  omega

theorem excursion {m : ℤ} (high : H-m ≤ p.2) :
    u-l-m-40*d ≤ p.1 ∧ p.1 ≤ u-l+m+40*d := by
  have := B.projection
  omega

end At

def cost (S l : ℤ) (p q : Site) :=
  Box.dist p (0,-l) + Box.dist p q + Box.dist q (S-l,0)

theorem cost_lower : S-2*p.1+2*q.2 ≤ cost S l p q ∧
    S-2*p.1+2*q.2 ≤ cost S l q p := by
  simp only [cost,Box.dist]
  omega

namespace Rail
variable (R : Rail S Z d l H N t v)
include R

theorem cost_bound {i j : ℤ} (a : 0 ≤ i) (b : i ≤ j) (c : j ≤ N) :
    cost S l (v i) (v j) ≤ S+2*H+52*d := by
  have := R.forward a (b.trans c)
  have := R.speed i j a b c
  have := R.backward (a.trans b) c
  unfold cost
  omega

theorem variation {i j : ℤ} (a : 0 ≤ i ∧ i ≤ N) (b : 0 ≤ j ∧ j ≤ N) :
    (v j).2 - (v i).1 ≤ H+26*d := by
  have e := cost_lower (S := S) (l := l) (p := v i) (q := v j)
  rcases le_total i j with u|u
  · have := R.cost_bound a.1 u b.2
    omega
  · have := R.cost_bound b.1 u a.2
    omega

end Rail

namespace Scale
variable (K : Scale S Z d l)
include K

theorem lower (R : Anchored S Z d l (25*Z) (25*Z) N t v) {i : ℕ} (h : i < 4) :
    25*Z-14*d ≤ (v (t i)).2 := by
  have := K.positive
  have := K.size
  have := K.small
  have := K.offset
  have u := (R.toRail.anchor (j := 3) (by decide)).projection.2.2.2
  simp only [atStation,show (3:ℕ) ≠ 0 by decide,show (3:ℕ) ≠ 1 by decide,
    show (3:ℕ) ≠ 2 by decide,↓reduceIte] at u
  have x := R.side 3 (by decide)
  have y := R.side i h
  have z := R.toRail.variation (R.valid i h) (R.valid 3 (by decide))
  omega

theorem limit (R : Anchored S Z d l (25*Z) (25*Z) N t v) : l ≤ 500*Z+54*d := by
  have p := (R.toRail.anchor (j := 0) (by decide)).first
  have := K.lower R (i := 0) (by decide)
  simp only [Box.dist,atStation,↓reduceIte] at p
  omega

end Scale
end SquareHP.Wall
