module
public import TriAPX.WallDelay

/-! Supply and turn anchor coordinates and widths from the dimensions.
Each final group shares a turn number, with shift computed separately. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack Patch Slots

theorem Check.branch {U R : Type} {k : U → R} {x : U → Tape} {p : U → Prop}
    [DecidablePred p] {a b : U → ℤ} (h : Check k x p) (s : Signed k x a) (t : Signed k x b) :
    Signed k x (fun u => if p u then a u else b u) :=
  (Signed.choose h.run s t).congr fun _ => by simp only [decide_eq_true_eq]

namespace Sizes
variable {U R : Type} {k : U → R} {x : U → Tape} {P : U → Dimensions} (h : Sizes k x P)
include h

variable {i : U → ℕ}

theorem port : Signed k x (fun u => (P u).port) :=
  (Signed.const _ _ 25).mul (((Signed.const _ _ 1000).mul h.spacing).mul
    (.const _ _ (8*(1:ℤ)+1)))

theorem column (j : Count k x i) : Signed k x (fun u => (P u).column (i u)) :=
  ((Signed.const _ _ 100).mul ((Signed.nat j).add (.const _ _ 1))).mul h.large

theorem gate (j : Count k x i) : Signed k x (fun u => (P u).gate (i u)) :=
  (h.column j).add h.large

theorem socketSupply (j : Count k x i) : Signed k x (fun u => (P u).supply (i u)) :=
  (((h.gate j).sub h.port).sub (.const _ _ 20)).sub (h.stripWidth true j)

theorem initialCount (f : Bool) : Count k x (fun u => (P u).initial f) := by
  cases f
  · exact .const _ _ 0
  exact h.columns

theorem singles (f : Bool) : Count k x (fun u => (P u).singles f) := by
  have d := h.lanes.div (.const _ _ 2) (fun _ => by decide)
  cases f
  · exact d
  exact d.succ

theorem turnAt (f : Bool) (j : Count k x i) : Count k x (fun u => (P u).turn f (i u)) := by
  have a := j.sub (h.initialCount f)
  have b := h.singles f
  have m := ((Check.le a b).select a b).congr
    (fun u => (min_def (i u-(P u).initial f) ((P u).singles f)).symm)
  exact ((Count.const _ _ 2).mul m).add (.const _ _ (if f then 0 else 1))

theorem outward (j : Count k x i) : Signed k x (fun u => (P u).outward (i u)) :=
  ((Signed.const _ _ 30).add ((Signed.const _ _ 10).mul (Signed.nat j))).mul h.large

theorem delta (j : Count k x i) : Signed k x (fun u => (P u).delta (i u)) :=
  ((Signed.const _ _ 1000).mul h.tolerance).mul (Signed.nat j)

theorem reach (f : Bool) (j : Count k x i) :
    Signed k x (fun u => (P u).reach f (i u)) :=
  (h.outward (h.turnAt f j)).add (h.delta (j.sub (h.stem f)))

theorem relative (f : Bool) (j : Count k x i) :
    Signed k x (fun u => (P u).relative f (i u)) := by
  have test : Check k x (fun _ => f = true) := ⟨fun _ => f,Fast.const _ _ _,fun _ => Iff.rfl⟩
  exact test.branch
    ((Check.lt j h.columns).branch (h.socketSupply j) (h.supply.add (h.reach true j)))
    (h.reach false j).flip

theorem socketX (f : Bool) (j : Count k x i) :
    Signed k x (fun u => (P u).socketX f (i u)) :=
  h.middle.add (h.relative f j)

theorem tw (j : Count k x i) : Signed k x (fun u => (P u).tw (i u)) := by
  have b := Selects.bit ((j.modulo (.const _ _ 2) (fun _ => by decide)).eq (.const _ _ 0))
  have d := j.div (.const _ _ 2) (fun _ => by decide)
  exact Signed.pick b
    (fun u f => (P u).stripWidth f ((P u).initial f+i u/2))
    (fun f => h.stripWidth f ((h.initialCount f).add d))

end Sizes
end TriAPX.Program
