module

public import CubicHP.LayoutQuadratic
public import CubicHP.StackCompileSource

/-! Uniform machine counts for all complete layers and every initial block of a window. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open Sim Wires.Layout
variable {U R : Type} {k : U → R} {x : U → Tape} {n i t m : U → ℕ}
  {M : Computer} (E : Enumeration M)

theorem select {g : U → Prop} [DecidablePred g] (a : Fast k x (fun u => [decide (g u)]))
    (b : Count k x n) (c : Count k x m) : Count k x (fun u => if g u then n u else m u) := by
  apply Fast.congr (a.guard b c)
  intro u
  by_cases h : g u <;> simp [h]

theorem layer (p : Rates) (a : Count k x n) : Count k x (fun u => total E p (n u)) :=
  (Count.const k x (E.states.length*p.q)).add ((Count.const k x 3).mul
    ((((Count.const k x 2).mul a).succ.mul (Count.const k x p.b)).add (Count.const k x p.e)))

theorem steps (a : Count k x n) (b : Count k x t) :
    Count k x (fun u => updates E (n u) (t u)) := by
  apply ((b.mul (layer E (later E) a)).add
    ((((Count.const k x 3).mul b).mul b.pred).mul (Count.const k x (later E).b))).congr
  intro u
  exact (quadratic _ _ _).symm

theorem size (a : Count k x n) (b : Count k x t) :
    Count k x (fun u => windowSize E (n u) (t u)) :=
  (layer E Wires.Layout.first (a.add b)).add (steps E a b)

theorem earlier (p : Rates) (a : Count k x n) (b : Count k x i) :
    Count k x (fun u => prior E p (n u) (i u)) :=
  (Count.const k x (E.states.length*p.q)).add ((Count.const k x 3).mul
    ((b.mul (Count.const k x p.b)).add
      (select (g := fun u => n u < i u) (a.succ.le b)
        (Count.const k x p.e) (Count.const k x 0))))

theorem cell (p : Rates) (a : Count k x n) (b : Count k x i) :
    Count k x (fun u => p.cell (n u) (i u)) := by
  have eq : Fast k x (fun u => [decide (i u = n u)]) := by
    apply ((a.le b).andBits (b.le a)).congr
    intro u
    simp only [Bool.eq_iff_iff.mpr (show (decide (n u ≤ i u) && decide (i u ≤ n u)) = true ↔
      decide (i u = n u) = true by simp; omega)]
  exact (Count.const k x p.b).add (select eq (Count.const k x p.e) (Count.const k x 0))

end CubicHP.Machine.Stack.Pins
