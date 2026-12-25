module

public import FccHP.View

/-! A chart can test the clock at any marker with adjacent strips
inside the patch. -/
@[expose] public section
namespace FccHP.Fold
open Rising
variable {w : Word} {f : Fold w} {x d v p q : Site} {l u : ℤ → ℤ}
  {N k M : ℕ} {y z t j : ℤ} {i : Idx w}

structure Sight (N : ℕ) (l u : ℤ → ℤ) (y z t j : ℤ) : Prop where
  left : Successive l u y z
  right : Successive l u z t
  start : Deep N y
  stop : Deep N t
  low : -(N : ℤ)+(z-y) ≤ j ∧ j ≤ (N : ℤ)-(z-y)
  high : -(N : ℤ)+(t-z) ≤ j ∧ j ≤ (N : ℤ)-(t-z)

namespace Sight
variable (s : Sight N l u y z t j)
include s

theorem deep : Deep N z := by
  have := s.left.lt
  have := s.right.lt
  have := s.start
  have := s.stop
  unfold Deep at *
  omega

theorem interior : -(N : ℤ) < j ∧ j < N := by
  have := s.left.lt
  have := s.low
  omega

end Sight

namespace Bounded
variable (a : f.Bounded x d v p q N k M l u)

include a in
theorem sight_view (s : Sight N l u y z t j) :
    f.View (middle x d v p l z j) d v p q (z-y) (t-z) :=
  ⟨a.slab.frame,a.toRising.upper_ray s.deep s.stop s.right s.high,
    a.toRising.lower_ray s.start s.deep s.left s.low⟩

theorem sight_arms (s : Sight N l u y z t j) :
    (a.Lower y z i ∨ a.Upper z t i) ↔ ∃ b : Piece w k M, b.finish = i ∧
      f.Fits b (middle x d v p l z j) d v p (z-y) (t-z) := by
  have low := a.toRising.lower_coords s.start s.deep s.left j
  have high := a.toRising.upper_coords s.deep s.stop s.right j
  constructor
  · rintro (⟨b,e,h⟩|⟨b,e,h⟩)
    · exact ⟨b,e,.inl ((low.equiv b).mp h)⟩
    · exact ⟨b,e,.inr ((high.equiv b).mp h)⟩
  · rintro ⟨b,e,h|h⟩
    · exact .inl ⟨b,e,(low.equiv b).mpr h⟩
    · exact .inr ⟨b,e,(high.equiv b).mpr h⟩

theorem shared_clock {x' d' v' p' q' : Site} {l' u' : ℤ → ℤ} {N' : ℕ} {y' z' t' j' : ℤ}
    (b : f.Bounded x' d' v' p' q' N' k M l' u')
    (s : Sight N l u y z t j) (s' : Sight N' l' u' y' z' t' j')
    (eq : middle x d v p l z j = middle x' d' v' p' l' z' j')
    (other : b.Correct y' z' t' i) : a.Correct y z t i := by
  obtain ⟨axis,norm⟩ := a.toRising.compare b.toRising s.deep s.right.left s.interior
    s'.deep s'.right.left s'.interior eq
  have chart := b.sight_view s'
  rw [← eq] at chart
  intro r hr
  obtain ⟨c,e,h⟩ := (b.sight_arms s').mp (other r hr)
  rw [← eq] at h
  exact (a.sight_arms s).mpr ⟨c,e,(a.sight_view s).transfer chart axis norm h⟩

end Bounded
end FccHP.Fold
