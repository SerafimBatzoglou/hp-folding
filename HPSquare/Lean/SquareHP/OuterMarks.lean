module

public import SquareHP.PlainEnds

/-! A numbered block can be placed in the descending direction even
    after the last object, where there is no next owner. -/
@[expose] public section
namespace SquareHP.Draw
variable {c : Times} {E : Finset ℕ} {a b : ℕ} {x y : Ports} {S : Regions}

theorem Spelled.paths (u : Spelled c E a b x y S) (mono : ∀ r, r ≤ 4 → Monotone (c r)) :
    Bundle x y (fun r => c r b-c r a) S := by
  obtain ⟨ord,v,h,p,_⟩ := u
  exact h.bundle ord (fun r i => (Nat.add_sub_of_le (mono r i ord)).symm) p

end SquareHP.Draw

namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance)

theorem outer_marks (j : ℕ) (h : j ≤ A.s.groups) (x y : ℤ) (E : Finset ℕ) :
    ∃ S, Spelled (A.plan.timer 10) E (A.plan.marksStart 10 j) (A.plan.marksEnd 10 j)
      (southPort x y) (southPort x (y-A.markDrop)) S ∧
    ∀ r, r ≤ 4 → ∀ p, S r p → x-A.s.slack < p.1 ∧ p.1 < x+A.s.slack ∧
      y-A.markDrop ≤ p.2 ∧ p.2 ≤ y := by
  have w : j ≤ A.plan.size.countF 10 := h
  have u : (A.plan.axisX 10 (A.plan.marksEnd 10 j):ℤ) =
      A.plan.axisX 10 (A.plan.marksStart 10 j)+A.markDrop := by
    rw [A.plan.marks_length w,show A.plan.size.pitch 10 = 3 by rfl,
      show A.plan.size.wNat = A.s.wNat by rfl]
    unfold markDrop
    omega
  have a := (A.plan.marks_ribbon A.scaled Size.Plan.mobileBlock j).toSouth x
    (y+A.plan.axisX 10 (A.plan.marksStart 10 j))
  refine ⟨_,⟨(A.plan.marks_order 10 j).le,_,a,?_,?_⟩,?_⟩
  · intro r _
    unfold Size.Plan.axisX at u
    simp only [imageTable,Function.comp_apply,southbound,point,Size.Plan.axisX,southPort,
      Prod.mk.injEq]
    exact ⟨⟨trivial,by omega⟩,trivial,by omega⟩
  · intro k _ _ _ r _
    apply neighbor
    dsimp only [imageTable,Function.comp_apply,southbound,point]
    omega
  rintro r i _ ⟨q,b,rfl⟩
  have d := A.plan.marks_strip A.scaled Size.Plan.mobileBlock (j := j) i b
  have g := A.plan.mark_band (l := 10) (j := j) i b
  have := A.s.slack_lower
  have := A.s.big
  unfold Size.Plan.markBand at g
  rw [show A.plan.size = A.s by rfl] at g
  unfold Size.Plan.stripAt at d
  dsimp only [southbound]
  omega

end SquareHP.Rails.Instance
