module

public import CubicHP.StackTestIndex

/-! Construct the entire ten-query to ternary conversion and project arbitrary assignments in polynomial time. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Literals

open Amplify Clause Constraint
variable {U R : Type} {k : U → R} {x : U → Tape}
    {l m : U → ℕ} {d : ℕ} {T : ∀ u, Tests (l u) (m u) d}

structure Available (k : U → R) (x : U → Tape) {l m : U → ℕ}
    (T : ∀ u, Tests (l u) (m u) d) : Prop where
  len : Count k x l
  vars : Count k x m
  get : ∀ (V : Type) (f : V → U) (z : V → Tape) (j : ∀ v, Fin (l (f v))),
    Fast (fun v => k (f v)) z (fun v => x (f v)) →
    Count (fun v => k (f v)) z (fun v => (j v).val) →
    Access (fun v => k (f v)) z (fun v => T (f v)) j

theorem Available.ternary {t : ∀ u, Tests (l u) (m u) 10}
    (h : Available k x t) (pos : ∀ u, 0 < l u) :
    Supplies k x (fun u => toProblem (t u) (pos u)) := by
  have c := h.len.mul (Count.const k x (Constraint.factor 10))
  have b := h.vars.add ((h.len.mul (.const k x (2^10))).mul (.const k x 11))
  apply Fast.pair b
  apply Table.ofFn c
  intro V f z i src idx
  obtain ⟨j,w,r⟩ := unpack (l := fun v => l (f v)) (d := 10) i idx
  have a := h.get V f z (fun v => (number.symm (i v)).1.1) src j
  apply Fast.testBits (p := fun v => toProblem (t (f v)) (pos (f v))) (j := i)
  · exact a.literal (Pins.count_from h.vars src) j w r
  · intro y
    exact (a.signs w r).truth fun q => decide (∃ j, y j = q j)

theorem projection {y : ∀ u, Assignment (vars (l u) (m u) d)}
    (b : Count k x m) (h : Fast k x (fun u => binary (List.ofFn (y u)))) :
    Fast k x (fun u => binary (List.ofFn (project (l := l u) (m := m u) (k := d) (y u)))) := by
  apply (h.take b).congr
  intro u
  unfold binary
  rw [← List.map_take]
  apply congrArg (List.map finTwoEquiv)
  apply List.ext_getElem
  · rw [List.length_take,List.length_ofFn,List.length_ofFn]
    exact min_eq_left (Nat.le_add_right ..)
  · intro i _ _
    rw [List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
    rfl

end CubicHP.Machine.Stack.Literals
