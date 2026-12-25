module

public import SquareFold.PlainGap

/-! Physical parity, spacing and reversal facts for the fixed
center set and the two partner inventories. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareHP SquareFold.Units

variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {x y : ℤ}

def Sides (A B : Finset (Idx w)) := ∃ b, A ⊆ side w b ∧ B ⊆ side w (!b)

theorem arm_sides (w : Word) (c : ℕ) : Sides (arms w c).1 (arms w c).2 := by
  unfold arms
  dsimp only
  split
  · exact ⟨smallColor w,first_sub _ _,first_sub _ _⟩
  refine ⟨!smallColor w,first_sub _ _,?_⟩
  rw [Bool.not_not]
  exact first_sub _ _

theorem signed_flip (a : x ∈ X rev A) : -x ∈ X (!rev) A := by
  obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp a
  exact Finset.mem_image.mpr ⟨i,h,by cases rev <;> simp [coord]⟩

theorem Sides.spaced (a : Sides A B) (rev : Bool) : FourApart (X rev (centers A)) := by
  intro x i z j l
  obtain ⟨u,m,rfl⟩ := Finset.mem_image.mp i
  obtain ⟨v,t,rfl⟩ := Finset.mem_image.mp j
  obtain ⟨_,p,_⟩ := a
  have e := (mem_side.mp (p (center_sub A m))).2.trans (mem_side.mp (p (center_sub A t))).2.symm
  have g := center_gap m t
  have h := center_gap t m
  have eq : u.val % 2 = v.val % 2 := by
    by_cases i : u.val % 2 = 0 <;> by_cases j : v.val % 2 = 0 <;>
      simp [evenIdx,i,j] at e <;> omega
  cases rev <;> simp [coord] at l ⊢ <;> omega

theorem Sides.distance (a : Sides A B) (i : x ∈ X rev (centers A)) (j : y ∈ X (!rev) B) :
    -Sites.period w+5 ≤ x+y ∧ x+y ≤ Sites.period w-5 ∧ (x+y)%2 = 1 := by
  obtain ⟨u,m,rfl⟩ := Finset.mem_image.mp i
  obtain ⟨v,t,rfl⟩ := Finset.mem_image.mp j
  obtain ⟨b,p,q⟩ := a
  have e := (mem_side.mp (p (center_sub A m))).2
  have f := (mem_side.mp (q t)).2
  have g := u.isLt
  have h := v.isLt
  cases b <;> cases rev <;> simp [evenIdx,coord,Sites.period] at e f ⊢ <;> omega

end SquareFold.Alignment
