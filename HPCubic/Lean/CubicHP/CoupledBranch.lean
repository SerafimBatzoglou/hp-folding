module

public import CubicHP.BendSample

/-! Coupled singles and the reduction after the ordinary arm proof. -/
@[expose] public section
namespace CubicHP.Ratio
open CubicHP.Machine.Stack LocalPlan

namespace Cost

variable {U : Type} {x : U → Bits} {c : U → Timing} {i j : U → ℕ} {a : U → ℕ → ℕ}

theorem Profile.firstRun (q : Profile x c) (l : Num x i) (t : Num x j) :
    Num x (fun w => (c w).firstRun (i w) (j w)) :=
  (q.time ((q.site l).add t)).sub (q.clock l)

theorem Times.insertHead (q : Times x a) (t : Num x j) :
    Times x (fun w => Single.insertHead (j w) (a w)) := by
  constructor
  intro V g y n src k
  exact (k.eq (Num.lit _ 0)).cond ((t.via g src).sub (Num.lit _ 1))
    (q.access g src (k.sub (Num.lit _ 1)))

end Cost

namespace Single

noncomputable def coupledSingle : Painter := fun c i h =>
  basic (c.gap i) h (insertHead (c.firstRun i 2) (c.earlyTime i)) (c.lateTime i (h+2))

theorem coupled_works : Works .coupled coupledSingle := by
  intro c z i h g _ _ _ _ p
  obtain ⟨l,_,a,r⟩ := p
  have q := Timing.Pool.bend g (m := h+1) r l (le_refl 2) (by omega) (.inl a)
  exact basic_ok q

theorem coupled_fast : Fast coupledSingle := by
  intro U x c i h j q l m t
  have u := (q.firstTimes l).insertHead (q.firstRun l (Cost.Num.lit _ 2))
  exact u.basic (q.finalTimes l (m.add (Cost.Num.lit _ 2))) (q.gap l) m t

theorem coupled_solved : Solved .coupled := ⟨coupledSingle,coupled_fast,coupled_works⟩

theorem all_of_five (tip : Solved .tip) (extra : Solved .extra)
    (boost : Solved .boost) (unit : Solved .unit) (eight : Solved .eight) :
    ∀ s, Solved s := by
  intro s
  cases s with
  | plain => exact plain_solved
  | coupled => exact coupled_solved
  | tip => exact tip
  | extra => exact extra
  | boost => exact boost
  | unit => exact unit
  | eight => exact eight

end Single

theorem five_suffice (tip : Single.Solved .tip) (extra : Single.Solved .extra)
    (boost : Single.Solved .boost) (unit : Single.Solved .unit) (eight : Single.Solved .eight)
    (doubles : Double.Solved) (circular : CircularWalk) : Target :=
  families_suffice (Single.all_of_five tip extra boost unit eight) doubles circular

end CubicHP.Ratio
