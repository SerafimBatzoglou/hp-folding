module

public import CubicHP.StackLayer

/-! Generate the complete initial and transition gate lists for the paired source input. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open Sim Wires.Layout
variable {U V R : Type} {k : U → R} {x : U → Tape}

open BinarySource Wires
variable {M : Computer} (E : Enumeration M) {n m d h : U → ℕ}

theorem initial_layer {a : U → Tape} (src : Fast k x a)
    (width : Count k x n) (base : Count k x m) (len : Count k x d)
    (j : ∀ u, Fin (d u+1)) (idx : Count k x (fun u => (j u).val))
    (δ : ∀ u, Pin M (n u) → ℕ) :
    Rows k x (fun u => (Wires.Layout.layer
      (initial M (Hardware.start _) (tape (a u) (j u))) (E.pins (n u))
      (m u) Wires.Layout.slot (δ u)).rows) := by
  apply assemble E width base (fun _ => prices_initial _ _)
  · intro q
    simp only [initial]
    apply Built.lit
    exact (bit_count len).pred
  · intro W f z i r b s
    exact initial_cell M (q := fun v => j (f v)) (c := i) (count_from len r)
      (count_from idx r) (count_from width r) b (r.trans (src.pull f)) s

theorem next_layer (p : Rates) (width : Count k x n) (base : Count k x m)
    (prev : Count k x h) (δ : ∀ u, Pin M (n u) → ℕ) :
    Rows k x (fun u => (Wires.Layout.layer E.next (E.pins (n u)) (m u)
      (number E p (h u)) (δ u)).rows) := by
  apply assemble E width base (fun _ => prices_later E)
  · exact next_state E p width prev
  · intro W f z i r b s
    exact next_cell E p (count_from width r) (count_from prev r) i b s

end CubicHP.Machine.Stack.Pins
