module

public import SquareHP.GraphPrograms

/-! Read the three relevant edges and emit either one row or an
    empty list. All coordinate equality tests use the graph tape. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack NPComplete.CookLevin

def record {n : ℕ} (e : CubicHP.EdgeTriple n) :=
  pairBits (unary e.1.val) (pairBits (unary e.2.1.val) (unary e.2.2.val))

def keep {n : ℕ} (G : CubicHP.Graph n) (e : CubicHP.EdgeTriple n) :=
  if G.triangle e then [record e] else []

theorem filter_records {n : ℕ} (G : CubicHP.Graph n) (l : List (CubicHP.EdgeTriple n)) :
    (l.filter (fun t => decide (G.triangle t))).map record = l.flatMap (keep G) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    by_cases h : G.triangle e <;> simp [keep,h] at ih ⊢ <;> exact ih

theorem order {n : ℕ} (G : CubicHP.Graph n) :
    (Bridge.triangles G).map record =
    (List.finRange n).flatMap (fun a => (List.finRange n).flatMap
      (fun b => (List.finRange n).flatMap (fun c => keep G (a,b,c)))) := by
  rw [Bridge.triangles,filter_records]
  simp only [Bridge.allRows,List.product,List.flatMap_assoc,List.flatMap_map]

variable {U R : Type} {k : U → R} {x : U → Tape} {g : U → Graphs.Data}
  {e : ∀ u, CubicHP.EdgeTriple (g u).n}

theorem left_bit {p : U → ℕ × ℕ} (a : Fast k x (fun u => Patches.pairBitsOf (p u))) :
    Count k x (fun u => (p u).1) := a.first
theorem right_bit {p : U → ℕ × ℕ} (a : Fast k x (fun u => Patches.pairBitsOf (p u))) :
    Count k x (fun u => (p u).2) := a.second

theorem row_test (t : Graphs.Emits k x g)
    (ac : Count k x (fun u => (e u).1.val)) (ab : Count k x (fun u => (e u).2.1.val))
    (bc : Count k x (fun u => (e u).2.2.val)) :
    Fast k x (fun u => [decide ((g u).edges.triangle (e u))]) := by
  have i := t.ac (i := fun u => (e u).1) ac
  have j := t.ab (i := fun u => (e u).2.1) ab
  have l := t.bc (i := fun u => (e u).2.2) bc
  have a := (left_bit j).eq (left_bit i)
  have b := (right_bit j).eq (left_bit l)
  have c := (right_bit l).eq (right_bit i)
  apply (a.andBits (b.andBits c)).congr
  intro u
  simp only [List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,CubicHP.Graph.triangle]

theorem row_output (t : Graphs.Emits k x g)
    (ac : Count k x (fun u => (e u).1.val)) (ab : Count k x (fun u => (e u).2.1.val))
    (bc : Count k x (fun u => (e u).2.2.val)) :
    Table k x (fun u => keep (g u).edges (e u)) := by
  have w : Fast k x (fun u => record (e u)) := Fast.pair ac (Fast.pair ab bc)
  apply Fast.congr ((row_test (e := e) t ac ab bc).guard (Table.single w) (Table.nil k x))
  intro u
  by_cases h : (g u).edges.triangle (e u) <;> simp [keep,h]

end SquareHP.Binary.IO
