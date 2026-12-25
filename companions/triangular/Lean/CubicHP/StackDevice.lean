module

public import CubicHP.StackSlices

/-! Polynomial-time emission of each bounded machine simulation on the actual paired candidate prefix. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open Sim Wires.Layout
variable {U V R : Type} {k : U → R} {x : U → Tape}

open BinarySource
variable {M : Computer} (E : Enumeration M) {n t m d : U → ℕ} {a : U → Tape}

theorem simulate (src : Fast k x a) (len : Count k x d)
    (j : ∀ u, Fin (d u+1)) (idx : Count k x (fun u => (j u).val))
    (width : Count k x n) (time : Count k x t) (base : Count k x m)
    (pos : ∀ u, Cell (n u)) (atPos : Count k x (fun u => (pos u).val)) (s : Symbol) :
    Layout.Emits k x (fun u => device E (Hardware.start _) (tape (a u) (j u))
      (.inr (pos u,s)) (t u) (m u) Wires.Layout.slot) := by
  apply Layout.Emits.make
  · exact (observation E (fun _ => Hardware.start _) (fun u => tape (a u) (j u))
      (fun _ => Wires.Layout.slot) width time base pos atPos s).2
  · simp only [device_rows]
    have p := initial_layer E src (width.add time) base len j idx
      (fun u _ => Wires.Layout.slot (Hardware.start (d u)))
    have q := update_rows E Wires.Layout.first width time (base.add (size E width time))
    exact p.append q

end CubicHP.Machine.Stack.Pins
