module

public import CubicHP.StackRows

/-! Assembly of flat circuit blocks as one binary output with a count and output slot. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Layout

open Clause Wires.Layout NPComplete.CookLevin
variable {U V R : Type} {k : U → R} {x : U → Tape}

def code (b : Wires.Layout.Block) := pairBits (unary b.out) (tableBits (b.rows.map encode))

def Emits (k : U → R) (x : U → Tape) (b : U → Wires.Layout.Block) :=
  Fast k x (fun u => code (b u))

variable {b a : U → Wires.Layout.Block} {n : U → ℕ} {f : U → Op}

theorem Emits.out (h : Emits k x b) : Count k x (fun u => (b u).out) := Fast.first h

theorem Emits.rows (h : Emits k x b) : Table k x (fun u => (b u).rows.map encode) := Fast.second h

theorem Emits.len (h : Emits k x b) : Count k x (fun u => (b u).rows.length) :=
  h.rows.len.congr fun _ => List.length_map _

theorem Emits.pull (h : Emits k x b) (p : V → U) :
    Emits (fun v => k (p v)) (fun v => x (p v)) (fun v => b (p v)) := Fast.pull h p

theorem Emits.make (o : Count k x (fun u => (b u).out))
    (rows : Table k x (fun u => (b u).rows.map encode)) : Emits k x b :=
  Fast.pair o rows

theorem Emits.wire (h : Count k x n) : Emits k x (fun u => ⟨[],n u⟩) :=
  .make h (.nil _ _)

theorem Emits.prepend {l : U → List Wires.Layout.Row}
    (r : Table k x (fun u => (l u).map encode)) (h : Emits k x b) :
    Emits k x (fun u => front (l u) (b u)) := by
  refine Emits.make (b := fun u => front (l u) (b u)) h.out ?_
  simpa only [front,List.map_append] using r.append h.rows

theorem Emits.gate (p : Emits k x a) (q : Emits k x b) (base : Count k x n)
    (op : Gates k x f) :
    Emits k x (fun u => ⟨(a u).rows ++ (b u).rows ++ [⟨(a u).out,(b u).out,f u⟩],
      n u + (a u).rows.length + (b u).rows.length⟩) := by
  let row := fun u => (⟨(a u).out,(b u).out,f u⟩ : Wires.Layout.Row)
  have r := record (g := row) p.out q.out op
  apply Emits.make ((base.add p.len).add q.len)
  simpa only [List.map_append,List.map_cons,List.map_nil] using
    (p.rows.append q.rows).append (.single r)

theorem Emits.combine {X : Type} {g h : U → Gen X} {ρ : U → X → ℕ}
    (base : Count k x n) (op : Gates k x f)
    (p : Emits k x (fun u => g u (n u) (ρ u)))
    (q : Emits k x (fun u => h u (n u + (g u (n u) (ρ u)).rows.length) (ρ u))) :
    Emits k x (fun u => Wires.Layout.combine (f u) (g u) (h u) (n u) (ρ u)) :=
  p.gate q base op

end CubicHP.Machine.Stack.Layout
