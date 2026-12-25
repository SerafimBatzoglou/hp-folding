module

public import SquareFold.SiteBlock

/-! The remaining insertion geometry can be expressed just in
terms of finite sets of possible sites, with no schedules. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP SquareFold.Units
open Replay (blockCost)

def Before (s t : Finset ℤ) (n k : ℤ) (q : ℤ × ℤ) (X Y : Finset ℤ) :=
  (∀ x ∈ X, Turn x (lx s t n k q)) ∧ (∀ y ∈ Y, Turn y (ly s t n k q))

def After (s t : Finset ℤ) (n k : ℤ) (p : ℤ × ℤ) (X Y : Finset ℤ) :=
  (∀ x ∈ X, Turn (tx s t n k p) x) ∧ (∀ y ∈ Y, Turn (ty s t n k p) y)

def Initial {w : Word} (b : Board w) (m : Bool) (s t : Finset ℤ) (k cost : ℤ) :=
  cost = 0 ∨ ∃ X Y, Rectangle b X Y ∧ cost = blockCost m (Rectangle.size X Y) ∧
    ∀ q, Belongs s t k q → Earliest s t k q → Before s t b.n k q X Y

def Following {w : Word} (b : Board w) (m : Bool) (s t : Finset ℤ)
    (k : ℤ) (p : ℤ × ℤ) (cost : ℤ) :=
  cost = 0 ∨ ∃ X Y, Rectangle b X Y ∧ cost = blockCost m (Rectangle.size X Y) ∧
    After s t b.n k p X Y ∧ ∀ q, Adjacent s t k p q → Before s t b.n k q X Y

variable {w : Word} {b : Board w} {m : Bool} {s t X Y : Finset ℤ}
  {k start : ℤ} {post : ℤ × ℤ → ℤ} {p : ℤ × ℤ}

theorem After.room (a : After s t b.n k p X Y) (f : Frame s t b.n b.hit)
    (i : Belongs s t k p) (r : Rectangle b X Y) : ¬ overlap s t p.1 (-1-p.2) := by
  obtain ⟨x,hx⟩ := r.first
  obtain ⟨y,hy⟩ := r.second
  have dx := (a.1 x hx).1
  have dy := (a.2 y hy).1
  have d := (r.all x hx y hy).inside
  apply (i.draw f).clear.mp
  unfold tx ty at *
  unfold gap at *
  omega

theorem intervals (f : Frame s t b.n b.hit) (first : Initial b m s t k start)
    (later : ∀ p, Belongs s t k p → Following b m s t k p (post p)) :
    Bridges b m s t k start post where
  empty _ hi := by
    rcases first with e|⟨X,Y,r,e,_⟩
    · omega
    rw [e]
    exact (r.beginBlock m).place
  first q i l := by
    rcases first with e|⟨X,Y,r,e,a⟩
    · rw [e]
      exact .start ((i.opens f).mpr l)
    rw [e]
    exact (r.beginBlock m).resume (a q i l).1 (a q i l).2
  between p q a H h := by
    rcases later p a.prev with e|⟨X,Y,r,e,g,u⟩
    · rw [e,add_zero]
      exact a.direct f h
    rw [e]
    exact (r.after f a.prev h g.1 g.2).resume (u q a).1 (u q a).2
  last q i _ H h hi := by
    rcases later q i with e|⟨X,Y,r,e,g,_⟩
    · rw [e,add_zero] at hi ⊢
      exact h.close f i hi
    rw [e]
    exact (r.after f i (h.pay f i (g.room f i r)) g.1 g.2).place

end SquareFold.Sites
