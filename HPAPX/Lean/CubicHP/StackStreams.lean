module

public import CubicHP.StackFlatten

/-! Build concatenated gate blocks in either order from one indexed generator. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open Sim Wires.Layout
variable {U V R : Type} {k : U → R} {x : U → Tape}

def Rows (k : U → R) (x : U → Tape) (r : U → List Wires.Layout.Row) :=
  Table k x (fun u => (r u).map Layout.encode)

variable {r s : U → List Wires.Layout.Row} {n : U → ℕ}

theorem Rows.congr (a : Rows k x r) (e : ∀ u, r u = s u) : Rows k x s := funext e ▸ a

theorem Rows.nil (k : U → R) (x : U → Tape) : Rows k x (fun _ => []) := Table.nil k x

theorem Rows.append (a : Rows k x r) (b : Rows k x s) :
    Rows k x (fun u => r u ++ s u) := by
  simpa only [Rows,List.map_append] using Table.append a b

theorem Rows.gate {g : U → Wires.Layout.Row} (l : Count k x (fun u => (g u).left))
    (r : Count k x (fun u => (g u).right)) (op : Layout.Gates k x (fun u => (g u).op)) :
    Rows k x (fun u => [g u]) := Table.single (Layout.record l r op)

theorem Rows.of_emit {b : U → Block} (h : Layout.Emits k x b) :
    Rows k x (fun u => (b u).rows) := h.rows

theorem count_from {f : V → U} {z : V → Tape} (h : Count k x n) (a : Fast (fun v => k (f v)) z (fun v => x (f v))) :
    Count (fun v => k (f v)) z (fun v => n (f v)) :=
  a.trans (h.pull f)

def Each (k : U → R) (x : U → Tape) (n : U → ℕ) (rows : ∀ u, Fin (n u) → List Wires.Layout.Row) :=
  ∀ (W : Type) (f : W → U) (z : W → Tape) (i : ∀ w, Fin (n (f w))),
    Fast (fun w => k (f w)) z (fun w => x (f w)) →
    Count (fun w => k (f w)) z (fun w => (i w).val) →
    Rows (fun w => k (f w)) z (fun w => rows (f w) (i w))

variable {rows : ∀ u, Fin (n u) → List Wires.Layout.Row}

theorem Rows.all (c : Count k x n) (h : Each k x n rows) :
    Rows k x (fun u => (List.finRange (n u)).flatMap (rows u)) := by
  have b := Table.ofFn (y := fun u i => tableBits ((rows u i).map Layout.encode)) c h
  have t : Table k x (fun u => (List.ofFn (fun i => (rows u i).map Layout.encode)).map tableBits) := by
    simpa only [List.map_ofFn,Function.comp_def] using b
  simpa only [Rows,List.map_flatten,List.map_map,Function.comp_def,List.flatMap_def,List.ofFn_eq_map] using Table.flatten t

theorem Rows.back (c : Count k x n) (h : Each k x n rows) :
    Rows k x (fun u => (List.finRange (n u)).reverse.flatMap (rows u)) := by
  simp only [List.finRange_reverse,List.flatMap_map]
  apply Rows.all c
  intro W f z i a j
  apply h _ f z (fun w => (i w).rev) a
  exact ((count_from c a).sub j.succ).congr fun _ => (Fin.val_rev _).symm

end CubicHP.Machine.Stack.Pins
