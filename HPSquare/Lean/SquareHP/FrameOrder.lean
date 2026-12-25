module

public import SquareHP.FrameParts

/-! Assemble the five physical interior sections. Both adjacency and
    order are consequences of the same signed steps. -/
@[expose] public section
namespace SquareHP.Strip.Track.Drawn
variable {B : Track} {Q e : ℤ} (H : B.Drawn Q e)
include H

theorem link (j : ℕ) (h : j+1 < 10) :
    if B.v.1 = 1 then (B.p j).1+B.rad j = (B.p (j+1)).1-B.rad (j+1)
    else (B.p j).1-B.rad j = (B.p (j+1)).1+B.rad (j+1) := by
  have := H.chain.step j h
  rcases H.full.1 with u|u <;> rw [this,u] <;> simp [shift] <;> omega

theorem boundaries :
    (B.endBar false).lo = B.span.lo ∧ (B.endBar true).hi = B.span.hi ∧
    B.core.lo = (B.endBar false).hi ∧ B.core.hi = (B.endBar true).lo := by
  have a := H.link 0 (by decide)
  have c := H.link 8 (by decide)
  by_cases h : B.v.1 = 1 <;>
    norm_num [endBar,bar,span,core,part,segment,h] at a c ⊢ <;> omega

theorem order {a : ℤ} (small : a ≤ B.Z) :
    Section.Partition B.core B.first (B.divider false) B.second (B.divider true) B.third a ∨
    Section.Partition B.core B.third (B.divider false) B.second (B.divider true) B.first a := by
  have b := H.link 2 (by decide)
  have c := H.link 3 (by decide)
  have d := H.link 5 (by decide)
  have g := H.link 6 (by decide)
  have x := (H.dividers false).length
  have y := (H.dividers true).length
  have z := H.slots.2.1.length
  have m := H.two.lower
  have p := H.pos
  have u : a ≤ (B.divider false).hi-(B.divider false).lo := by omega
  have w : a ≤ (B.divider true).hi-(B.divider true).lo := by omega
  by_cases h : B.v.1 = 1
  · left
    refine ⟨?_,?_,?_,?_,?_,?_,u,w,?_⟩
    all_goals
      norm_num [core,first,second,third,divider,slot,bar,part,segment,h] at b c d g z ⊢
    all_goals omega
  · right
    refine ⟨?_,?_,?_,?_,?_,?_,u,w,?_⟩
    all_goals
      norm_num [core,first,second,third,divider,slot,bar,part,segment,h] at b c d g z ⊢
    all_goals omega

end SquareHP.Strip.Track.Drawn
