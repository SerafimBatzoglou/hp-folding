module

public import CubicHP.StackForms

/-! Program selection for two consecutive blocks of variable lengths. -/
@[expose] public section
namespace CubicHP.Machine.Stack

variable {U R : Type} {k : U → R} {x : U → Tape} {l m : U → ℕ}

/-- Separate two consecutive variable-size blocks without requiring either to be nonempty. -/
theorem Fast.sumIndex {i : ∀ u, Fin (l u + m u)}
    (y : ∀ u, Fin (l u + m u) → Tape)
    (b : Count k x l) (t : Count k x (fun u => (i u).val))
    (left : ∀ (V : Type) (f : V → U) (j : ∀ v, Fin (l (f v))),
      Count (fun v => k (f v)) (fun v => x (f v)) (fun v => (j v).val) →
      Fast (fun v => k (f v)) (fun v => x (f v))
        (fun v => y (f v) (finSumFinEquiv (.inl (j v)))))
    (right : ∀ (V : Type) (f : V → U) (j : ∀ v, Fin (m (f v))),
      Count (fun v => k (f v)) (fun v => x (f v)) (fun v => (j v).val) →
      Fast (fun v => k (f v)) (fun v => x (f v))
        (fun v => y (f v) (finSumFinEquiv (.inr (j v))))) :
    Fast k x (fun u => y u (i u)) := by
  apply Fast.branch (Pins.less t b)
  · let V := {u : U // decide ((i u).val < l u) = true}
    let j := fun v : V => (⟨(i v.val).val,of_decide_eq_true v.property⟩ : Fin (l v.val))
    exact left V Subtype.val j (t.pull Subtype.val)
  · let V := {u : U // decide ((i u).val < l u) = false}
    have ge (v : V) : l v.val ≤ (i v.val).val :=
      le_of_not_gt (of_decide_eq_false v.property)
    let j := fun v : V => (⟨(i v.val).val-l v.val,by
      have := ge v
      have := (i v.val).isLt
      omega⟩ : Fin (m v.val))
    apply (right V Subtype.val j ((t.sub b).pull Subtype.val)).congr
    intro v
    exact congrArg (y v.val) (Fin.ext (Nat.add_sub_of_le (ge v)))

end CubicHP.Machine.Stack
