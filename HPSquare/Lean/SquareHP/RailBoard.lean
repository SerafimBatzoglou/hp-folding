module

public import SquareHP.MobileWord

/-! In the interval from the first rail port to the last, classify
    every site by its height relative to rows 9 and 15. At either
    jog include the full closed vertical in the bridge's own band. -/
@[expose] public section
namespace SquareHP.Draw

structure Board where
  S : ℤ
  Z : ℤ
  w : ℤ

namespace Board
variable (B : Board)

structure Good : Prop where
  wide : 4000*B.Z ≤ B.S
  fine : 10000*B.w < B.Z
  big : 100 ≤ B.w

def inset (l : ℕ) := if l = 10 then 1200*B.Z else 200*B.Z
def lift (l : ℕ) :=
  if l = 4 then 25*B.Z+1000*B.w
  else if l = 9 then 50*B.Z+2000*B.w
  else if l = 10 then 50*B.Z+3000*B.w
  else if l = 15 then 50*B.Z+4000*B.w
  else 125*B.Z+5000*B.w
def axis (l : ℕ) := (l:ℤ)+2+B.lift l

def jog := 1050*B.Z
def edge9 := 9+B.lift 9
def mid9 := B.edge9-25*B.Z
def edge15 := 15+B.lift 15
def mid15 := B.edge15+75*B.Z

def base9 (x : ℤ) := if B.jog ≤ x ∧ x ≤ B.S-B.jog then B.mid9 else B.edge9
def cap9 (x : ℤ) := if B.jog < x ∧ x < B.S-B.jog then B.mid9 else B.edge9
def base15 (x : ℤ) := if B.jog < x ∧ x < B.S-B.jog then B.mid15 else B.edge15
def cap15 (x : ℤ) := if B.jog ≤ x ∧ x ≤ B.S-B.jog then B.mid15 else B.edge15

def tag (p : Site) : ℕ :=
  if p.2 < B.base9 p.1 then 4
  else if p.2 ≤ B.cap9 p.1 then 9
  else if p.2 < B.base15 p.1 then 10
  else if p.2 ≤ B.cap15 p.1 then 15
  else 16

def Within (l : ℕ) (p : Site) :=
  B.inset l ≤ p.1 ∧ p.1 ≤ B.S-B.inset l ∧ 3 < p.2 ∧ B.tag p = l

end Board
end SquareHP.Draw

namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance)

def board : Board := ⟨A.plan.S,A.s.unitZ,A.s.wNat⟩

theorem board_good : A.board.Good := by
  refine ⟨?_,?_,Int.ofNat_le.mpr A.s.big⟩
  · have := A.plan.S_lower
    rw [A.scale_eq] at this
    exact this
  change 10000*(A.s.wNat:ℤ) < A.s.unitZ
  have := A.s.slack_lower
  have := A.s.slack_gap
  have h : 1000*A.s.lambdaZ ≤ A.s.unitZ := A.fixed.scale.fine
  omega

end SquareHP.Rails.Instance
