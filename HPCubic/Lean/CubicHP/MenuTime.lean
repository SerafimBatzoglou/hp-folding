module

public import CubicHP.SingleMenu

/-! Test each family and select one with exactly the requested payment. -/
@[expose] public section
namespace CubicHP.Ratio
open Arm LocalPlan Weave CubicHP.Machine.Stack
noncomputable section
open scoped Classical

namespace Cost

variable {U : Type} {x : U → Bits} {c : U → Timing} {i h r : U → ℕ}

theorem Num.singleHeight (u : Num x r) (s : Single) :
    Num x (fun v => s.height (r v)) := by
  cases s with
  | plain => exact Num.div u.succ (Num.lit _ 2)
  | tip => exact u.div (Num.lit _ 2)
  | extra | coupled => exact Num.div (u.sub (Num.lit _ 1)) (Num.lit _ 2)
  | boost | unit => exact Num.div (u.sub (Num.lit _ 2)) (Num.lit _ 2)
  | eight => exact Num.lit _ 2

theorem Num.singlePrice (u : Num x h) (s : Single) :
    Num x (fun v => s.price (h v)) := by
  have d := (Num.lit _ 2).mul u
  cases s with
  | plain => exact d.sub (Num.lit _ 1)
  | tip => exact d
  | extra | coupled => exact d.succ
  | boost | unit => exact d.add (Num.lit _ 2)
  | eight => exact Num.lit _ 8

theorem Profile.fits (q : Profile x c) (k : Num x i) (u : Num x h) (s : Single) :
    Test x (fun v => s.Fits (c v) (i v) (h v)) := by
  have pos := (Num.lit _ 0).lt u
  have le := u.cmp (Num.lit _ 3)
  have a := q.between k (Num.lit _ 0)
  have b := q.tight k (Num.lit _ 0)
  have p := q.pool k u (u.add (Num.lit _ 2))
  have t := q.pool k u (u.add (Num.lit _ 3))
  cases s with
  | plain => exact pos.and (q.pool k u u.succ)
  | tip => exact pos.and p
  | extra => exact ((Num.lit _ 2).cmp u).and ((u.cmp (Num.lit _ 28)).and t)
  | coupled => exact pos.and (le.and (((Num.lit _ 3).cmp a).and p))
  | boost => exact pos.and (le.and ((((Num.lit _ 4).cmp a).or
      ((a.eq (Num.lit _ 3)).and b.neg)).and t))
  | unit => exact pos.and (le.and ((a.eq (Num.lit _ 3)).and (b.and t)))
  | eight =>
    exact (u.eq (Num.lit _ 2)).and
      (((q.index k.succ).eq ((q.index k).add (Num.lit _ 3))).and (q.octet k))

theorem Profile.accept (q : Profile x c) (k : Num x i) (u : Num x r) (s : Single) :
    Test x (fun v => s.Accept (c v) (i v) (r v)) := by
  have z := u.singleHeight s
  exact ((z.singlePrice s).eq u).and (q.fits k z s)

end Cost

namespace Single
open Cost

abbrev Artist := Timing → ℕ → ℕ → Bool → Line

def Timed (f : Artist) :=
  ∀ {U : Type} {x : U → Bits} {c : U → Timing} {i h j : U → ℕ} {d : U → Bool},
    Profile x c → Num x i → Num x h → Test x (fun v => d v) → Num x j →
    Location x (fun v => f (c v) (i v) (h v) (d v) (j v))

def draw (f : Single → Artist) (ss : List Single) (c : Timing) (i r : ℕ) (d : Bool) : Line :=
  let s := choose c i r ss
  f s c i (s.height r) d

theorem timed_draw {f : Single → Artist} (a : ∀ s, Timed (f s))
    (ss : List Single) {U : Type} {x : U → Bits} {c : U → Timing}
    {i r j : U → ℕ} {d : U → Bool} (q : Profile x c) (k : Num x i)
    (u : Num x r) (t : Test x (fun v => d v)) (m : Num x j) :
    Location x (fun v => draw f ss (c v) (i v) (r v) (d v) (j v)) := by
  induction ss with
  | nil => exact a .plain q k (u.singleHeight .plain) t m
  | cons s ss ih =>
    apply ((q.accept k u s).loc (a s q k (u.singleHeight s) t m) ih).congr
    intro v
    simp only [draw,choose]
    split <;> rfl

end Single
end
end CubicHP.Ratio
