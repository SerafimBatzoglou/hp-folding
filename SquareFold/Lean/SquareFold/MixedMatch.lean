module

public import SquareFold.MixedPaid

/-! Use the position one past the first partner as a common
reference. A singleton has its only site just before the reference.
Thus a center may follow it at reference distance two. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP Alignment Alignment.Match
open SquareFold.Directed (Marks extraL extraR lastL)
open Sites (Board)
variable {w : Word} {b : Board w} {n : ℤ}

def Hit (b : Board w) (center single : Bool) (z : ℤ) :=
  if center then b.hit z else b.hit (z-1) ∧ (single = false → b.hit (z+1))

def Gap (x : ℤ) (i s : Bool) (y : ℤ) (j : Bool) :=
  x + (if !i && s && j then 2 else 4) ≤ y ∧ (y-x)%2 = 0

structure Pair where
  direct : Bool
  x : ℤ
  y : ℤ
  single : Bool

namespace Pair

def value (p : Pair) : ℤ := if p.single then 3 else 4

def offer (p : Pair) : Offer :=
  if p.direct then ⟨true,p.x,1-p.y,p.single,false,p.value⟩
  else ⟨false,-p.y,if p.single then p.x-1 else p.x+1,p.single,false,p.value⟩

structure Valid (b : Board w) (p : Pair) : Prop where
  l : Hit b p.direct p.single p.x
  r : Hit b (!p.direct) p.single p.y
  gap : Gap p.x p.direct p.single p.y (!p.direct)
  room : p.y + (if p.direct && p.single then 2 else 4) ≤ p.x+b.n

def Before (p q : Pair) :=
  Gap p.x p.direct p.single q.x q.direct ∧
  Gap q.y (!q.direct) q.single p.y (!p.direct)

variable {p q : Pair}

theorem Valid.marks (a : Valid b p) : Marks b p.offer := by
  obtain ⟨u,v,_,_⟩ := a
  rcases p with ⟨i,x,y,s⟩
  cases i <;> cases s <;> constructor <;>
    simp [Hit,offer,left,right,front,extraL,extraR,lastL,width] at u v ⊢
  all_goals first | assumption | (convert u.1 using 1; omega) | exact u.2 | exact v.1 |
    (convert v.1 using 1; omega) | (convert v.2 using 1; omega)

theorem Valid.ends (a : Valid b p) : Span b.n p.offer ∧
    1 < inner b.n p.offer ∧ 1 < outer b.n p.offer := by
  obtain ⟨_,_,d,e⟩ := a
  rcases p with ⟨i,x,y,s⟩
  cases i <;> cases s <;>
    simp [Gap,Span,offer,inner,outer,width,span,left,right,front,liftBit] at d e ⊢ <;>
    split_ifs <;> omega

theorem price (p : Pair) : p.offer.charge = p.value ∧ p.value = startPrice p.offer := by
  unfold offer
  split <;> exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1500000 in
theorem Before.step (a : Before p q) (far : q.x+2 ≤ q.y) :
    Mixed.Entry n p.offer q.offer ∧ nested n p.offer q.offer := by
  obtain ⟨l,r⟩ := a
  rcases p with ⟨i,x,y,s⟩
  rcases q with ⟨j,u,v,t⟩
  cases i <;> cases j <;> cases s <;> cases t <;>
    simp [Gap,offer,Mixed.Entry,entryX,entryY,width,left,right,front,nested,span,
      Alignment.advance,lap,liftBit] at l r far ⊢ <;> split_ifs <;> omega

end Pair
end SquareFold.Mixed
