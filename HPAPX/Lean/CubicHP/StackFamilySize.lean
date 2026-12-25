module

public import CubicHP.StackPinNumber
public import CubicHP.LayoutFamilySize

/-! Compute the exact gate count and output slot of the actual APX family at every valid threshold. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open Sim Wires.Layout
variable {U R : Type} {k : U → R} {x : U → Tape} {n i t m : U → ℕ}
  {M : Computer} (E : Enumeration M)

open NPComplete.CookLevin Computability BinarySource Ratios

theorem digit_count {w c q : U → ℕ} (a : Count k x w) (b : Fast k x (fun u => encodeNat (c u)))
    (d : Count k x q) : Count k x (fun u => digits (w u) (c u) (q u)) :=
  select (Scale.shift_zero b a) (a.mul d.succ) (.const k x 0)

variable {T : Task} (A : T.Approximation) (H : Hardware T)
  {r : U → Factor} {u : U → T.Input} {j : ∀ v, Fin (Machine.levels A (r v))}

theorem count_fast (a : Scale.Setup A H r x u (fun v => (j v).val)) :
    Count r x (fun v => count H A (r v) (u v) (j v)) := by
  have left := size H.first (.const r x 0) a.test
  have right := digit_count a.width a.limit (size H.second a.width a.score)
  have f := (left.add (.const r x 4)).add right
  exact f.add (a.len.succ.mul (f.add (.const r x 3)))

structure Input where
  ratio : Factor
  src : T.Input
  test : Fin (Machine.levels A ratio)

def payload (z : Input A) := pairBits (request z.ratio)
  (pairBits (T.enc z.src) (unary z.test.val))

theorem ready : Scale.Setup A H Input.ratio (payload A) Input.src (fun z => z.test.val) := by
  have a := Fast.refl Input.ratio (payload A)
  exact Scale.setup A H a.first a.second.first a.second.second (fun z => z.test.isLt)

def block (z : Input A) := program H z.src A z.ratio z.test

theorem row_count : Count Input.ratio (payload A) (fun z => (block A H z).rows.length) := by
  apply (count_fast A H (j := Input.test) (ready A H)).congr
  intro z
  unfold block
  rw [← family,Wires.Layout.size,(family_count H A z.ratio z.src z.test).1]

theorem result : Count Input.ratio (payload A) (fun z => (block A H z).out) := by
  have a := ready A H
  apply ((a.len.add a.len.succ).add (count_fast A H (j := Input.test) a)).pred.congr
  intro z
  exact (family_count H A z.ratio z.src z.test).2.symm

end CubicHP.Machine.Stack.Pins
