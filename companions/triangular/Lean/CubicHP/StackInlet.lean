module

public import CubicHP.LayoutInlet

/-! Polynomial-time generation of source, variable and blank tape gates. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open Sim Wires.Layout
variable {U V R : Type} {k : U → R} {x : U → Tape}

open Wires BinarySource
variable {n w m j i : U → ℕ} {a : U → Tape}

theorem bit_count (b : Count k x n) : Count k x (fun u => bits (n u)) := b.add b.succ

theorem atom_fast {op : U → Layout.Op} (base : Count k x m) (d : Count k x n)
    (g : Layout.Gates k x op) : Layout.Emits k x (fun u => atom (m u) (n u) (op u)) :=
  (Layout.Emits.wire d).gate (.wire d) base g

theorem gate_if {p : U → Prop} [DecidablePred p] {l r : U → Block}
    (t : Fast k x (fun u => [decide (p u)])) (y : Layout.Emits k x l) (z : Layout.Emits k x r) :
    Layout.Emits k x (fun u => if p u then l u else r u) := by
  apply (t.guard y z).congr
  intro u
  by_cases e : p u <;> simp [e]

theorem less {l r : U → ℕ} (a : Count k x l) (b : Count k x r) :
    Fast k x (fun u => [decide (l u < r u)]) := a.succ.le b

theorem inlet_fast (base : Count k x m) (d : Count k x n) (len : Count k x j)
    (width : Count k x w) (idx : Count k x i) (src : Fast k x a) (s : Symbol) :
    Layout.Emits k x (fun u => inlet (m u) (n u) (j u) (w u) (i u) (a u) s) := by
  have b := idx.sub width
  have t := Count.len src
  have v := b.sub t
  have r := bit_count d
  have blank : Layout.Emits k x (fun u => fixed (m u) (n u) s none) :=
    atom_fast base r.pred (.const _ _ (fun _ _ => flag (none = s)))
  unfold inlet
  refine gate_if (less idx width) blank (gate_if (less b t) ?_
    (gate_if (less v len) ?_ blank))
  · apply atom_fast base r.pred
    intro _ _
    apply ((src.discard b).inspect
      (fun o => decide (flag (some (o.getD false) = s) = 1))).congr
    intro u
    rw [List.head?_drop]
  · exact atom_fast base (r.sub v.succ)
      (.const _ _ (fun z _ => flag (some (finTwoEquiv z) = s)))

theorem initial_cell (M : Computer) {q : ∀ u, Fin (n u+1)} {c : ∀ u, Cell (w u)}
    (d : Count k x n) (len : Count k x (fun u => (q u).val)) (width : Count k x w)
    (idx : Count k x (fun u => (c u).val)) (src : Fast k x a) (s : Symbol) :
    Built k x (fun u => @Wires.Layout.slot (bits (n u))) (fun u =>
      initial M (Hardware.start _) (tape (a u) (q u)) (.inr (c u,s))) := by
  intro r base
  simp only [inlet_eq]
  exact inlet_fast base d len width idx (src.pair (Fast.const k x [])) s

end CubicHP.Machine.Stack.Pins
