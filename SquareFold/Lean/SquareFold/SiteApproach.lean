module

public import SquareFold.SiteNeighbors

/-! An interface at the moment just before a base pair. The pair
can be first, follow another pair, or follow a reversed block. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP Drawing SquareFold.Units

def Done {w : Word} (b : Board w) (m : Bool) (s t : Finset ℤ) (k : ℤ) (q : ℤ × ℤ) (H : ℤ) :=
  History b m 0 (tx s t b.n k q) (ty s t b.n k q) H

inductive Approach {w : Word} (b : Board w) (m : Bool) (s t : Finset ℤ)
    (k : ℤ) (q : ℤ × ℤ) : ℤ → Prop
  | start (op : Cuts.opens (heads s) (reflect (-1) (heads t)) (q.1,-1-(-1-q.2))) :
      Approach b m s t k q 0
  | enter {p : ℕ} {u v H : ℤ} (prev : History b m p u v H) (pv : p ≤ 2)
      (l : b.hit u) (r : b.right v)
      (et : Entry s q.1 (lx s t b.n k q) u p)
      (ft : Entry t (-1-q.2) (ly s t b.n k q) v p)
      (later : p=0 → ¬ Cuts.opens (heads s) (reflect (-1) (heads t)) (q.1,-1-(-1-q.2))) :
      Approach b m s t k q H

variable {w : Word} {b : Board w} {m : Bool} {s t : Finset ℤ} {k H : ℤ} {p q : ℤ × ℤ}

theorem Adjacent.direct (a : Adjacent s t k p q) (f : Frame s t b.n b.hit)
    (h : Done b m s t k p H) : Approach b m s t k q H := by
  have i := a.prev.draw f
  exact .enter h (by decide) i.left.end_hit i.right.end_hit (a.enterX f) (a.enterY f)
    (fun _ => a.later f)

namespace Approach

theorem pay (h : Approach b m s t k q H) (f : Frame s t b.n b.hit)
    (j : Belongs s t k q) (no : ¬ overlap s t q.1 (-1-q.2)) :
    Done b m s t k q (H+price m s t q) := by
  cases h with
  | start op =>
    rw [zero_add]
    exact (j.draw f).first m no op
  | enter g v l r e d a => exact (j.draw f).next g v l r e d no a

theorem close (h : Approach b m s t k q H) (f : Frame s t b.n b.hit)
    (j : Belongs s t k q) (high : 5 < H+price m s t q) :
    Nonempty (Placement b.sites m (H+price m s t q)) := by
  by_cases no : ¬ overlap s t q.1 (-1-q.2)
  · exact History.place (h.pay f j no)
  have bad := not_not.mp no
  cases h with
  | start op =>
    have u : price m s t q ≤ 4 := Match.alone bad m
    omega
  | enter g v l r e d a =>
    cases m with
    | true => exact (j.draw f).terminal g v l r e d bad
    | false =>
      rw [price,Replay.omitted bad,add_zero]
      exact g.place

end Approach
end SquareFold.Sites
