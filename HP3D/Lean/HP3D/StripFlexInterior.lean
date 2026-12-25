module

public import HP3D.StripFlexConsume
public import HP3D.StripFlexStretch

/-! Two physical interior moves. General stretching earns the change in the number of positive flags. A split pair also earns its premium. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

variable {s : Burst.Shape} {c f : Flags} {d : ℕ}

theorem fromMask (a : s.checked) (h : s.fits c) :
    ∃ d ∈ table s.i, Six.allows d c := by
  simp only [Burst.Shape.checked,decide_eq_true_eq] at a
  simp only [Burst.Shape.fits,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [← a.2.2.2.2] at h
  have m := packed h.2
  have g := Nat.div_add_mod (code c) (2^s.shift)
  rw [h.1.2,add_zero] at g
  rw [mul_comm,g] at m
  obtain ⟨d,p,r⟩ := List.mem_flatMap.mp m
  rw [a.2.1,← h.1.1] at r
  exact ⟨d,p,words_sound r⟩

theorem stretched (a : s.checked) (b : s.base ≤ 384) (h : s.fits c)
    (l : f.length≤27) (e : Stretch c f) (x : Bool) :
    Move s.i s.i f x ((c.count true:ℤ)-f.count true) := by
  obtain ⟨d,p,r⟩ := fromMask a h
  obtain ⟨v,z,w,g⟩ := e.quote r
  simp only [Burst.Shape.fits,Bool.and_eq_true,decide_eq_true_eq] at h
  have t := (of_decide_eq_true a : s.i<1490 ∧ (entry s.i).count=s.n ∧
    s.n ≤ 23 ∧ (face s.i).meter=s.n+1+s.base ∧ masks s.i s.shift=s.bits)
  rw [h.1.1,← t.2.1] at z
  exact inside a b ⟨d,p,z⟩ l g x (by omega)

theorem splitPair {l r : Flags} (a : s.checked) (b : s.base ≤ 384)
    (h : d ∈ table s.i) (m : code (l++true::r) ∈ words s.n d)
    (e : (l++true::r).length=s.n) (y z x : Bool) :
    Move s.i s.i (l++y::z::r) x ((bid (arcAt d l.length) [y,z]:ℤ)-1) := by
  rw [← e] at m
  have q := expand (words_sound m) y z
  have g := pairs (arcAt d l.length) y z
  have t := a
  simp only [Burst.Shape.checked,decide_eq_true_eq] at t
  rw [e,← t.2.1] at q
  refine inside a b ⟨d,h,q⟩ ?_ ?_ x ?_ <;>
    simp only [List.length_append,List.length_cons] at * <;> omega

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
