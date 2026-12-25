module

public import SquareHP.Variation

/-! The upper central anchors cannot achieve their required separation
    by lateral displacement. They must use the full vertical slack. -/
@[expose] public section
namespace SquareHP.Wall
variable {S Z d l M N : ℤ} {t u : ℕ → ℤ} {v w : ℤ → Site}

def Middle (i : ℕ) := i = 1 ∨ i = 2

theorem Middle.lt {i : ℕ} (h : Middle i) : i < 4 := by unfold Middle at h; omega

theorem Middle.station {i : ℕ} (h : Middle i) (size : 4000*Z ≤ S) (z : 0 ≤ Z) :
    900*Z ≤ atStation S Z i := by
  unfold Middle at h
  unfold atStation
  split_ifs <;> omega

structure High (S Z d l H N : ℤ) (t : ℕ → ℤ) (v : ℤ → Site) : Prop
    extends Rail S Z d l H N t v where
  height : ∀ i, Middle i → H-60*d ≤ (v (t i)).2
  level : 25*Z ≤ H ∧ H ≤ 125*Z

namespace Scale
variable (K : Scale S Z d l)
include K

theorem lower_high (R : Anchored S Z d l (25*Z) (25*Z) M t v) :
    High S Z d l (25*Z) M t v := by
  have := K.positive
  have := K.small
  exact ⟨R.toRail,fun _ h => by have := K.lower R h.lt; omega,by omega⟩

theorem upper_high (R : Anchored S Z d l (25*Z) (25*Z) M t v)
    (B : Anchored S Z d l (125*Z) (75*Z) N u w)
    (sep : ∀ i, Middle i → 100*Z-20*d < supDist (v (t i)) (w (u i))) :
    High S Z d l (125*Z) N u w := by
  have := K.positive
  have := K.small
  refine ⟨B.toRail,?_,by omega⟩
  intro i h
  have g := h.station K.size (by omega : 0 ≤ Z)
  have m := K.limit R
  have a := K.lower R h.lt
  have b := B.side i h.lt
  have r := (R.toRail.anchor h.lt).projection
  have s := (B.toRail.anchor h.lt).projection
  have e := sep i h
  unfold supDist at e
  omega

end Scale
end SquareHP.Wall
