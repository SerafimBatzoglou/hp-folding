module

public import CubicHP.TrackAdjacent

/-! Bit-machine cost of the two adjustable geometric pieces. -/
@[expose] public section
namespace CubicHP.Ratio.Cost
open Slide Weave CubicHP.Machine.Stack

variable {U : Type} {x : U → Bits} {a b c d i : U → ℕ} {f : U → Line}

theorem Num.arch (p : Num x a) (q : Num x b) (j : Num x i) (X Y X' Y' Z : ℤ) :
    Location x (fun u => Board.arch X Y X' Y' Z (a u) (b u) (i u)) :=
  (j.cmp (Num.div (p.add q) (Num.lit _ 2))).loc
    (.xyz (.const _ X) (.const _ Y) (((Signed.const _ Z).add p.signed).sub j.signed))
    (.xyz (.const _ X') (.const _ Y') (((Signed.const _ Z).add j.signed).sub q.signed))

theorem Num.stair (j : Num x i) (X Y Z : ℤ) :
    Location x (fun u => Board.stair X Y Z (i u)) :=
  .xyz ((Signed.const _ X).sub (Num.div j (Num.lit _ 2)).signed)
    ((Signed.const _ Y).add (Num.div j.succ (Num.lit _ 2)).signed) (.const _ Z)

theorem Num.zig (p : Num x a) (q : Num x b) (j : Num x i) (X Y Z W : ℤ) :
    Location x (fun u => Board.zig X Y Z W (a u) (b u) (i u)) :=
  (j.cmp (Num.div (p.add q) (Num.lit _ 2))).loc
    (Num.stair (j.sub p) X Y Z) (Num.stair (q.sub j) X Y W)

theorem Num.ramp (p : Num x a) (j : Num x i) :
    Location x (fun u => Board.ramp (a u) (i u)) :=
  (j.cmp (Num.div p (Num.lit _ 2))).loc (.xyz (.const _ 0) (.const _ 0) j.signed.neg)
    (.xyz (.const _ 0) (.const _ 1) ((j.signed.sub p.signed).sub (.const _ 1)))

theorem Num.rise (r : Num x c) (m : Num x d) (j : Num x i) :
    Location x (fun u => Board.rise (c u) (d u) (i u)) :=
  (j.cmp (m.sub (Num.lit _ 1))).loc
    (Num.arch r.succ (m.sub (Num.lit _ 1)) j 1 2 1 1 (-1))
    ((j.cmp m).loc (.const _ (1,1,0)) ((j.cmp m.succ).loc (.const _ (1,2,0)) (.const _ (2,2,0))))

theorem Num.extendTurn (q : Num x b) (r : Num x c) (m : Num x d) (j : Num x i)
    (h : Location x (fun u => f u (i u))) :
    Location x (fun u => Board.extendTurn (f u) (b u) (c u) (d u) (i u)) :=
  (j.cmp q).loc h ((j.cmp r).loc (Num.zig q.succ r j 0 2 0 (-1)) (r.rise m j))

theorem Num.exchange (p : Num x a) (q : Num x b) (r : Num x c) (m : Num x d) (j : Num x i) :
    Location x (fun u => Board.exchange (a u) (b u) (c u) (d u) (i u)) := by
  apply q.extendTurn (f := fun u => Board.exchangeFront (a u) (b u)) r m j
  exact (j.cmp (q.sub (Num.lit _ 1))).loc
    ((j.cmp p).loc (p.ramp j) (Num.zig p.succ (q.sub (Num.lit _ 1)) j (-1) 1 (-1) 0))
    (.const _ (0,1,0))

theorem Num.adjacent (p : Num x a) (q : Num x b) (r : Num x c) (m : Num x d) (j : Num x i) :
    Location x (fun u => Board.adjacent (a u) (b u) (c u) (d u) (i u)) := by
  apply Num.extendTurn (f := fun u => Board.adjacentFront (a u) (b u)) (q.sub (Num.lit _ 1)) r m j
  exact (j.cmp p).loc (Num.arch (Num.lit _ 0) p j 0 0 0 1 0)
    (Num.arch p.succ (q.sub (Num.lit _ 1)) j (-1) 1 (-1) 2 0)

end CubicHP.Ratio.Cost
