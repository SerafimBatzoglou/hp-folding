module

public import SquareFold.SiteBase
public import SquareFold.ReplayBlock

/-! Reversed singletons. A switch uses odd advances of at least
three on both sides. Staying reversed uses two, or any larger even
advance, independently on each side. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP Drawing
open Replay (Event translate dues blockCost)

def Turn (u x : ℤ) := 3 ≤ x-u ∧ (x-u)%2=1
def Stay (u x : ℤ) := 2 ≤ x-u ∧ (x-u)%2=0

structure Back {w : Word} (b : Board w) (x y : ℤ) : Prop where
  l : b.hit x
  r : b.right y
  inside : 3 ≤ gap x y
  outside : 3 ≤ b.n-gap x y
  odd : gap x y%2=1

variable {w : Word} {b : Board w} {m : Bool} {x y u v H : ℤ} {P : ℤ → Prop}

theorem link {d : ℤ} (l : P u) (r : P x) (pos : d=2 ∨ d=3 ∨ d=4)
    (size : Size d.natAbs (x-u)) : Chain [d] (x-u) (fun i => P (u+i)) := by
  have q := Chain.step (n := d) (a := x-u) (d := 0) (A := fun i => P (u+i))
    (by simpa using l) (by omega) size (by intro; omega)
    (.nil (by simpa using r))
  rwa [add_zero] at q

theorem Turn.chain (t : Turn u x) (l : P u) (r : P x) :
    Chain [3] (x-u) (fun i => P (u+i)) :=
  link l r (by decide) ⟨t.1,t.2,by intro; omega⟩

def shortBack (u x : ℤ) := decide (x-u=2)

theorem Stay.chain (t : Stay u x) (l : P u) (r : P x) :
    Chain [if shortBack u x then 2 else 4] (x-u) (fun i => P (u+i)) := by
  simp only [shortBack,decide_eq_true_eq]
  split
  · exact link l r (by decide) ⟨t.1,t.2,fun _ => ‹_›⟩
  obtain ⟨a,d⟩ := t
  exact link l r (by decide) ⟨by change 4 ≤ x-u; omega,d,by intro; omega⟩

def Crossed {w : Word} (b : Board w) (m : Bool) (x y H : ℤ) :=
  b.hit x ∧ b.right y ∧ ∃ p, (p=1 ∨ p=2) ∧ History b m p x y H

namespace Back

theorem openBlock (a : Back b x y) (m : Bool) :
    Crossed b m x y (blockCost m 1) := by
  refine ⟨a.l,a.r,1,Or.inl rfl,?_⟩
  have hi := a.inside
  have lo := a.outside
  have h : History b m 1 (x+0) (y+0) (blockCost m 1) := by
    apply History.first (z := .back false false) (k := 0) ⟨by decide,trivial⟩
      (.nil (by simpa [Board.after] using a.l)) (.nil (by simpa using a.r))
      (by simp only [add_zero]; omega) (by omega) a.odd (.inl rfl) (fun _ => rfl)
    cases m <;> simp [Opening.loss,dues,Replay.crossed,blockCost,show gap x y ≠ 1 by omega,
      show b.n-gap x y ≠ 1 by omega]
  simpa only [add_zero] using h

theorem switch (a : Back b x y) (prev : History b m 0 u v H) (l : b.hit u) (r : b.right v)
    (tx : Turn u x) (ty : Turn v y) : Crossed b m x y (H+blockCost m 1) := by
  refine ⟨a.l,a.r,2,Or.inr rfl,?_⟩
  have hi := a.inside
  apply prev.next (z := .back false false) (by decide) ⟨by decide,trivial⟩
    (tx.chain l a.l) (ty.chain r a.r) (by omega)
  cases m <;> simp [Opening.loss,dues,Replay.crossed,blockCost,show gap x y ≠ 1 by omega]

theorem stay (a : Back b x y) (prev : Crossed b m u v H)
    (sx : Stay u x) (sy : Stay v y) : Crossed b m x y (H+2) := by
  obtain ⟨l,r,p,e,g⟩ := prev
  refine ⟨a.l,a.r,2,Or.inr rfl,?_⟩
  have hi := a.inside
  rcases e with rfl|rfl
  all_goals
    apply g.next (z := .back (shortBack u x) (shortBack v y)) (by decide)
      ⟨by decide,trivial⟩ (sx.chain l a.l) (sy.chain r a.r) (by omega)
    rw [Opening.loss,ite_eq_right (show gap x y ≠ 1 by omega)]
    rw [sub_zero]
    exact le_rfl

end Back
end SquareFold.Sites
