module

public import CubicHP.FiniteTable

/-! Compute the cumulative targets and signs from original times.
Access beyond the end is total, but never used for a direct credit. -/
@[expose] public section
namespace CubicHP.Ratio.Cost
open CubicHP.Machine.Stack LocalPlan

variable {U : Type} {x : U → Bits} {p : U → ℕ → Prop} {t : U → ℕ → ℕ}
  {i n b k : U → ℕ}

theorem Query.slot (a : Query x p) (l : Num x i) (h : Num x n) (u : Num x b) (j : Num x k) :
    Num x (fun v => LocalPlan.slot (p v) (i v) (n v) (b v) (k v)) :=
  h.locate ((l.tallyOf a).add (j.sub u)) a

theorem Query.sign (a : Query x p) (read : Access x t)
    (l : Num x i) (h : Num x n) (u : Num x b) (j : Num x k) :
    Test x (fun v => LocalPlan.sign (p v) (t v) (i v) (n v) (b v) (k v)) := by
  have start := a.slot l h u j
  have stop := a.slot l h u j.succ
  have c := read id (Writes.input _) start
  have d := read id (Writes.input _) stop
  have e := read id (Writes.input _) (stop.sub (Num.lit _ 1))
  exact (stop.lt h).and ((Num.lt start.succ stop).and
    ((Num.lt (c.add (Num.lit _ 2)) d).and (Num.eq e.succ d)))

theorem Query.row (a : Query x p) (read : Access x t)
    (l : Num x i) (h : Num x n) (u : Num x b) :
    Reads x (fun v => LocalPlan.row (p v) (t v) (i v) (n v) (b v)) := by
  let rows := fun v => LocalPlan.row (p v) (t v) (i v) (n v) (b v)
  have len : Reads x (fun v => (rows v).length) :=
    Num.capped ((a.sites l h).add u) 228
  have counts : Reads x (fun v => (rows v).counts) := by
    apply Reads.pi
    intro j
    exact (a.targets l (a.slot l h u (Num.lit _ j.val))).capped 378
  have signs : Reads x (fun v => (rows v).signs) := by
    apply Reads.pi
    intro j
    exact (a.sign read l h u (Num.lit _ j.val)).boolean
  intro r
  exact ((len.pair (counts.pair signs)) r.raw).iff fun _ => Row.raw_injective.eq_iff

theorem Input.front {s : U → Word} (a : Input x s) : Access x (fun u => Circle.forward (s u)) :=
  fun {_} g {_ _} src j => (a.via g src).forward j

theorem Input.back {s : U → Word} (a : Input x s) : Access x (fun u => Circle.backward (s u)) :=
  fun {_} g {_ _} src j => (a.via g src).backward j

end CubicHP.Ratio.Cost
