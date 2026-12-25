module
public import TriAPX.RowProfile

/-! From a lane index and its phase allowance, compute the nominal
duration and the time at which a specified test cell is reached. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack Patch
variable {U V R : Type} {k : U → R} {x : U → Tape} {P : U → Dimensions}

theorem Sizes.cells (h : Sizes k x P) : Signed k x (fun u => (P u).cells) :=
  ((Signed.const _ _ 10000).mul ((Signed.nat h.columns).add (.const _ _ 2))).sub (.const _ _ 1)

theorem Sizes.grid (h : Sizes k x P) : Signed k x (fun u => (P u).step) := by
  have g (u : U) : (P u).M.toNat / 100 = (P u).step.toNat := by
    have := (P u).grid.1
    omega
  exact Signed.nat ((h.large.pos.div (.const _ _ 100) (fun _ => by decide)).congr g) |>.congr
    fun u => Int.toNat_of_nonneg (P u).grid.2.2.le

structure LaneTime (k : U → R) (x : U → Tape) {P : U → Dimensions}
    (L : ∀ u, (P u).Lane) : Prop where
  sizes : Sizes k x P
  index : Count k x (fun u => (L u).i)
  budget : Signed k x (fun u => (L u).budget)

namespace LaneTime
variable {L : ∀ u, (P u).Lane} (h : LaneTime k x L)
include h

theorem pull {f : V → U} {z : V → Tape}
    (src : Fast (fun w => k (f w)) z (fun w => x (f w))) :
    LaneTime (fun w => k (f w)) z (fun w => L (f w)) :=
  ⟨h.sizes.pull src,Pins.count_from h.index src,h.budget.pull src⟩

theorem direction : Fast k x (fun u => [(L u).forward]) :=
  (h.index.modulo (.const _ _ 2) (fun _ => by decide)).eq (.const _ _ 1)

theorem ix (f : Bool) : Count k x (fun u => (L u).ix f) := by
  have t : Count k x (fun u => (L u).turnAt f) :=
    Selects.bit h.direction (fun u b => unary (if f = b then (L u).i-1 else (L u).i))
      (fun b => by cases f <;> cases b <;> first | exact h.index.pred | exact h.index)
  exact ((h.sizes.initialCount f).add (t.div (.const _ _ 2) (fun _ => by decide))).congr
    fun u => by rw [Dimensions.Lane.ix,Dimensions.atTurn,((L u).sides f).1]

theorem wall (f : Bool) : Signed k x (fun u => (L u).x f) := h.sizes.relative f (h.ix f)

theorem width (f : Bool) : Signed k x (fun u => (L u).width f) := h.sizes.stripWidth f (h.ix f)

theorem left : Signed k x (fun u => (L u).left) :=
  Signed.choose h.direction ((h.wall false).add (.const _ _ 10))
    (((h.wall false).sub (h.width false)).sub (.const _ _ 10))

theorem right : Signed k x (fun u => (L u).right) :=
  Signed.choose h.direction (((h.wall true).add (h.width true)).add (.const _ _ 10))
    ((h.wall true).sub (.const _ _ 10))

theorem lift : Signed k x (fun u => (P u).lift (L u).i) :=
  ((Signed.const _ _ 6).mul (((Signed.nat h.sizes.lanes).add
    (.const _ _ 1)).sub (Signed.nat h.index))).mul h.sizes.small

theorem vertical : Signed k x (fun u => (20+(L u).i : ℤ)*(P u).T) :=
  ((Signed.const _ _ 20).add (Signed.nat h.index)).mul h.sizes.pitch

theorem approach {a : U → ℤ} (p : Signed k x a) :
    Signed k x (fun u => approachExtra (P u).M ((P u).lift (L u).i) (a u)) :=
  (p.mul h.sizes.large).add (((Signed.const _ _ 200).mul p).mul h.lift)

theorem duration : Signed k x (fun u => (L u).duration) := by
  have b := (((h.right.sub h.left).add
    ((Signed.const _ _ 2).mul h.sizes.large)).add h.vertical).sub (.const _ _ 1)
  exact ((b.add (h.approach (.const _ _ 0))).add (h.approach
    (h.budget.sub (.const _ _ 0)))).add (((Signed.const _ _ 2).mul h.sizes.cells).mul h.lift)

theorem cell {j : U → ℤ} (a : Signed k x j) :
    Signed k x (fun u => (L u).cell (j u)) := by
  have b := (((Signed.const _ _ 2).mul h.sizes.large).add h.vertical).sub (.const _ _ 1)
  have c := ((b.add (a.mul h.sizes.grid)).sub h.left).add (h.approach (.const _ _ 0))
  exact (c.add ((((Signed.const _ _ 2).mul a).sub (.const _ _ 1)).mul h.lift)).sub h.sizes.port

end LaneTime
end TriAPX.Program
