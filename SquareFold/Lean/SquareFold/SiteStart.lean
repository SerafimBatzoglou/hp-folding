module

public import SquareFold.SitePeriod
public import SquareFold.DrawingBasis

/-! Place the first event using actual lifted heads x,y. A marked
outside pair is checked on the two neighbors facing away from the
open interval. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP Rung Drawing
open Replay (Feed)

variable {w : Word} {b : Board w} {x y d e : ℤ} {k : ℕ} {f : Feed}

def Outside (b : Board w) (x y : ℤ) (k : ℕ) : Prop :=
  k=0 ∨ (k=1 ∧ 5 ≤ b.n-gap x y ∧ b.hit (x-1) ∧ b.right (y-1))

theorem bonus (q : Outside b x y k) (pos : 0 < gap x y) :
    Opening.Bonus (b.n-gap x y) (gap x y+1) (gap x y+(b.n-gap x y)-1)
      (Present b.sites (gap x y+(b.n-gap x y)) (b.origin x)) k := by
  rcases q with rfl|⟨rfl,h,a,c⟩
  · exact Or.inl rfl
  rw [show gap x y+(b.n-gap x y)=b.n by omega]
  refine Or.inr ⟨rfl,h,b.present (by omega) (by omega) ?_,b.present (by omega) (by omega) ?_⟩
  · rw [show x+(gap x y+1)= -1-(y-1) by unfold gap; omega]
    exact c
  rw [show x+(b.n-1)=x-1+b.n by omega,b.plus]
  exact a

def initial (a : Chain f.a.tail d (b.after x)) (c : Chain f.b.tail e (fun i => b.right (y+i)))
    (room : 0 < gap (x+d) (y+e)) (far : gap x y < b.n) (odd : gap x y%2=1)
    (q : Outside b x y k) :
    Base b.sites f (gap (x+d) (y+e)) (2*k-Opening.loss (b.n-gap x y)) (b.after (x+d)) := by
  have := a.len
  have := c.len
  have := b.even
  have eq : gap (x+d) (y+e) = gap x y-d-e := by unfold gap; omega
  have len : gap x y + Opening.arcLength (b.n-gap x y) 0 = b.n :=
    show gap x y + (b.n-gap x y) = b.n by omega
  have l : Chain f.a.tail d (Present b.sites b.n (b.origin x)) :=
    a.map (fun i u v m => b.present u (by omega) m)
  have r : Chain f.b.tail e (fun i => Present b.sites b.n (b.origin x) (gap x y-i)) :=
    c.map (fun i u v m => b.present (by omega) (by omega)
      (show b.after x (gap x y-i) by rwa [b.opposite]))
  refine ⟨b.n-gap x y,gap x y,d,e,b.origin x,k,by omega,by omega,odd,?_,
    (b.bounds _).1,?_,?_,?_,?_,eq,room,le_rfl,?_⟩
  · rw [len]; exact b.fits
  · rw [len]; exact (b.bounds _).2
  · have z := bonus q (by omega)
    rw [show gap x y+(b.n-gap x y)=b.n by omega] at z
    rw [len]
    change Opening.Ready 0 _ _ _ _
    rw [Opening.Ready,ite_eq_left rfl,show gap x y+(b.n-gap x y)=b.n by omega]
    exact ⟨l.first,by simpa using r.first,z⟩
  · rw [len]; exact l
  · rw [len]; exact r
  rw [len]
  intro i li ui h
  apply b.present (by omega) (by omega)
  rw [← add_assoc]
  exact h

end SquareFold.Sites
