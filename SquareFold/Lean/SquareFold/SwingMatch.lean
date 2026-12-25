module

public import SquareFold.DirectedPaid

/-! A double is represented by its midpoint. The lifted coordinates on
the two arms then have the same parity, even at a change of orientation. -/
@[expose] public section
namespace SquareFold.Swing
open SquareHP Alignment Alignment.Match SquareFold.Directed
open Sites (Board)
variable {w : Word} {b : Board w} {n : ℤ}

def Hit (b : Board w) (center : Bool) (z : ℤ) :=
  if center then b.hit z else b.hit (z-1) ∧ b.hit (z+1)

theorem Hit.plus {i : Bool} {z : ℤ} (p : Hit b i z) : Hit b i (z+b.n) := by
  cases i
  · change b.hit (z+b.n-1) ∧ b.hit (z+b.n+1)
    rw [show z+b.n-1=z-1+b.n by omega,show z+b.n+1=z+1+b.n by omega,b.plus,b.plus]
    exact p
  exact (b.plus _).mpr p

def Gap (x y : ℤ) : Prop := x+4 ≤ y ∧ (y-x)%2 = 0

structure Matchup where
  direct : Bool
  x : ℤ
  y : ℤ

namespace Matchup

def offer (m : Matchup) : Offer :=
  if m.direct then ⟨true,m.x,1-m.y,false,false,4⟩
  else ⟨false,-m.y,m.x+1,false,false,4⟩

structure Valid (b : Board w) (m : Matchup) : Prop where
  l : Hit b m.direct m.x
  r : Hit b (!m.direct) m.y
  gap : Gap m.x m.y
  room : m.y+4 ≤ m.x+b.n

variable {m p : Matchup}

theorem Valid.marks (a : Valid b m) : Marks b m.offer := by
  obtain ⟨u,v,_,_⟩ := a
  cases m with
  | mk i x y =>
    cases i <;> constructor <;> simp only [Hit,offer,Bool.false_eq_true,↓reduceIte,Bool.not_true,Bool.not_false,
      left,right,front,extraL,extraR,lastL,width,add_zero,neg_neg] at u v ⊢
    all_goals first | assumption | (convert u.1 using 1; omega) | (convert u.2 using 1; omega) | (convert v.1 using 1; omega) | (convert v.2 using 1; omega)

theorem Valid.shape (a : Valid b m) : Shape b.n m.offer := by
  obtain ⟨_,_,⟨d,e⟩,room⟩ := a
  unfold offer
  split <;> constructor <;> first | rfl | (dsimp only; omega)

theorem Valid.span_eq (a : Valid b m) : span b.n m.offer = m.y-m.x+1 := by
  have g := a.gap.1
  rw [Alignment.span_eq]
  unfold offer
  split <;> simp only [width,Bool.false_eq_true,↓reduceIte] <;> split <;> omega

theorem Valid.clear (a : Valid b m) : 1 < inner b.n m.offer ∧ 1 < outer b.n m.offer := by
  have g := a.gap.1
  have r := a.room
  rw [inner,outer,a.span_eq]
  have h : width m.offer = 2 := by unfold offer; split <;> rfl
  rw [h]
  omega

theorem follows (l : Gap m.x p.x) (r : Gap p.y m.y) (c : p.x < p.y) :
    Entry n m.offer p.offer ∧ nested n m.offer p.offer := by
  obtain ⟨l,h⟩ := l
  obtain ⟨r,k⟩ := r
  unfold offer
  split <;> split <;>
    simp only [Entry,entryX,entryY,width,left,right,front,switchPrice,startPrice,nested,span,
      Alignment.advance,lap,liftBit,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte] <;>
    split_ifs <;> omega

end Matchup
end SquareFold.Swing
