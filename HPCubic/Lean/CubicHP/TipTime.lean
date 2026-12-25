module

public import CubicHP.TipTransfer

/-! A fixed number of clock probes suffices for the normalized turns. -/
@[expose] public section
namespace CubicHP.Ratio
open CubicHP.Machine.Stack
namespace Double.Tip
open Weave Cost

abbrev Painter := Clock → Clock → Bool → Line

def Fast (f : Painter) :=
  ∀ {U : Type} {x : U → Bits} {a b : U → Clock} {i : U → ℕ},
    (∀ k, Num x (fun w => a w k)) → (∀ k, Num x (fun w => b w k)) →
    Num x i → ∀ o, Location x (fun w => f (a w) (b w) o (i w))

def Good (f : Painter) := ∀ {a b}, Regular a 2 → Regular b 4 →
  Pair a b (f a b false) (f a b true)

def normalized := ∃ f, Fast f ∧ Good f

def actual (f : Painter) (o : Bool) : Draw := fun h u v =>
  let x := f (clock h false 2 u) (clock h true 4 v) o
  if o then insertPath h true 4 v x else insertPath h false 2 u x

end Double.Tip
namespace Cost
open Double Double.Tip

variable {U : Type} {x : U → Bits} {i l h : U → ℕ} {a : U → Clock} {p : U → Site}

theorem Num.oddHeight (n : Num x h) : Test x (fun w => h w % 2 = 1) :=
  (n.mod (Num.lit _ 2)).eq (.lit _ 1)

theorem Num.tipRank (n : Num x h) (s : Num x l) (k j : ℕ) :
    Num x (fun w => Tip.rank (h w) (l w) k j) :=
  n.oddHeight.cond (s.add (Num.lit _ (k-j))) (s.add (Num.lit _ j))

theorem Times.tipLag (u : Times x a) (n : Num x h) (s : Num x l) (k : ℕ) (t : Num x i) :
    Num x (fun w => lag (h w) (a w (l w)) (a w (l w+k)) (i w)) :=
  n.oddHeight.cond ((u.get (s.add (Num.lit _ k))).sub t) (t.sub (u.get s))

theorem Times.tipClock (u : Times x a) (n : Num x h) (o : Bool) (k j : ℕ) :
    Num x (fun w => clock (h w) o k (a w) j) :=
  u.tipLag n (n.last o) k (u.get (n.tipRank (n.last o) k j))

theorem Location.tipPut (q : Location x p) (n : Num x h) :
    Location x (fun w => put (h w) (p w)) := by
  have m := (n.last false).signed
  exact n.oddHeight.loc
    (.xyz (m.add q.second) ((m.add q.first).sub (.const _ 1)) ((Signed.const _ 1).sub q.third))
    (.xyz (m.add q.first) (m.add q.second) q.third)

end Cost
namespace Double.Tip
open Cost

theorem Fast.actual {f : Painter} (q : Fast f) (o : Bool) : Timed (Tip.actual f o) := by
  intro U x h i u v n y z j
  have t := @q U x (fun w => clock (h w) false 2 (u w)) (fun w => clock (h w) true 4 (v w))
  have p := y.tipClock n false 2
  have r := z.tipClock n true 4
  cases o
  · exact (t p r (y.tipLag n (n.last false) 2 j) false).tipPut n
  exact (t p r (z.tipLag n (n.last true) 4 j) true).tipPut n

theorem normalized.solved (z : normalized) : CapsSolved := by
  obtain ⟨f,t,g⟩ := z
  exact ⟨_,_,t.actual false,t.actual true,fun p =>
    (g (primary p).regular (secondary p).regular).turns p⟩

end Double.Tip

theorem normalized_and_circular (tips : Double.Tip.normalized) (circular : CircularWalk) :
    Target := turns_and_circular tips.solved circular

end CubicHP.Ratio
