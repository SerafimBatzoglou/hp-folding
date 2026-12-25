module

public import CubicHP.StackPadMove

/-! Inspect the original test only for a real vertex and enforce the exact source and destination bit equality. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Sockets

open Amplify Normalize Positions
variable {U R : Type} {k : U → R} {x : U → Tape} {p : U → Problem} {n : U → ℕ}
    (b : ∀ u, (p u).rows ≤ n u) {q : ∀ u, Fin (n u)} {e : ∀ u, Fin (n u) × Socket ports}

def check (P : Problem) (j : ℕ) (t : Triple) :=
  if h : j < P.rows then P.data.accepts ⟨j,h⟩ t else true

theorem check_fast (h : Supplies k x p) (i : Count k x (fun u => (q u).val))
    (t : Triple) : Fast k x (fun u => [check (p u) (q u).val t]) := by
  apply Fast.branch (Pins.less i h.rows)
  · let V := {u : U // decide ((q u).val < (p u).rows) = true}
    have lt (w : V) : (q w.val).val < (p w.val).rows := of_decide_eq_true w.property
    have g : Supplies _ _ (fun w : V => p w.val) := Fast.pull h Subtype.val
    apply ((g.access (fun w => ⟨(q w.val).val,lt w⟩) (i.pull Subtype.val)).2 t).congr
    intro w
    simp [check,lt w]
  · apply (Fast.const _ _ [true]).congr
    intro w
    simp [check,of_decide_eq_false w.property]

theorem relation (h : Supplies k x p) (t : Count k x (address (sockets ports) n e)) :
    Selects k x (fun u => (graph (p u) (b u)).rel (e u)) := by
  obtain ⟨i,s⟩ := split (e := e) (sockets ports) t
  have real := Selects.bit (Pins.less i h.rows)
  have d := (split (e := fun u => (graph (p u) (b u)).move (e u)) (sockets ports)
    (move b (e := e) h t)).2
  apply Selects.assemble
  intro y
  have res := Selects.bit (check_fast (q := fun u => (e u).1) h i y.1)
  let f := fun m : Bool × Bool × Socket ports × Socket ports =>
    if m.1 then
      (if m.2.1 ∧ y.1 m.2.2.1.1 = y.2 m.2.2.2.1 then (1 : LongCode.Bit) else 0)
    else 1
  have eq (u : U) : (graph (p u) (b u)).rel (e u) y =
      f (decide ((e u).1.val < (p u).rows),check (p u) (e u).1.val y.1,
         (e u).2,((graph (p u) (b u)).move (e u)).2) := by
    by_cases a : (e u).1.val < (p u).rows <;>
      simp only [graph,Normalize.forward,f,check,a,↓reduceDIte,decide_true,decide_false,
        Bool.false_eq_true,↓reduceIte]
    rfl
  simp only [eq]
  exact (real.pair (res.pair (s.pair d))).map f

end CubicHP.Machine.Stack.Sockets
