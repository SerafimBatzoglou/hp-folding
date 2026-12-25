module

public import CubicHP.StackMembership

/-! Read the true choice tokens to recover an assignment, with no matching or accuracy premise. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Forms

open Amplify Clause Constraint
variable {U R : Type} {k : U → R} {x : U → Tape}
    {l m : U → ℕ} {F : ∀ u, Formula (l u) (m u)}

variable {s : ∀ u, Finset (Fin (Clause.triples (l u)))}

private theorem both (a b : Prop) [Decidable a] [Decidable b] :
    [decide a && decide b] = [decide (a ∧ b)] := by
  by_cases h : a <;> simp [h]

theorem Ready.positive (h : Ready k x F) (a : Fast k x (fun u => marks (s u)))
    {j : ∀ u, Fin (m u)} (b : Count k x (fun u => (j u).val)) :
    Selects k x (fun u => assignment (F u) (s u) (j u)) := by
  let p := fun u => problem (F u) (h.pos u)
  let v := fun u => Positions.slots (p u)
  let q := fun u (i : Occ (l u)) => (F u).var i = j u ∧ serial (.choice i 1) ∈ s u
  have e : Fast k x (fun u => [decide (∃ i, q u i)]) := by
    let dec : ∀ u, DecidablePred (q u) := fun u i => by unfold q; infer_instance
    apply @Fast.someIndex U R k x (fun u => Occ (l u)) _ v q dec (h.len.mul (.const _ _ 3))
    intro W f z i src idx
    have t : Supplies _ _ (fun w => p (f w)) := src.trans (Fast.pull h.supply f)
    have g := Positions.match_var (o := i) (j := fun w => j (f w)) t
      (Pins.count_from b src) idx
    have r := Fast.marked (s := fun w => s (f w)) (i := fun w => serial (.choice (i w) 1))
      (src.trans (a.pull f)) ((Count.const _ _ 1).add ((Count.const _ _ 2).mul idx))
    exact (g.andBits r).congr fun w => both ((F (f w)).var (i w) = j (f w))
      (serial (.choice (i w) 1) ∈ s (f w))
  have t := (Selects.bit e).map fun b => if b then (1 : Bit) else 0
  simpa only [assignment,q,decide_eq_true_eq] using t

theorem Ready.assign (h : Ready k x F) (a : Fast k x (fun u => marks (s u))) :
    Fast k x (fun u => binary (List.ofFn (assignment (F u) (s u)))) := by
  apply Fast.assignment (y := fun u => assignment (F u) (s u)) h.vars
  intro W f z j src idx
  exact (h.pull (f := f) src).positive (s := fun w => s (f w))
    (src.trans (a.pull f)) (j := j) idx

end CubicHP.Machine.Stack.Forms
