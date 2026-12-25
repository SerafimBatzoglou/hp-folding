module

public import CubicHP.StackMixedRadix

/-! The three addresses and signs in every unit and chain clause of a Boolean predicate. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Literals

open Amplify Clause Constraint
variable {U R : Type} {k : U → R} {x : U → Tape}
    {l m : U → ℕ} {d : ℕ} {T : ∀ u, Tests (l u) (m u) d} {j : ∀ u, Fin (l u)}

theorem aux (vars : Count k x m) (idx : Count k x (fun u => (j u).val))
    (w : Assignment d) (i : Fin (d+1)) :
    Count k x (fun u => (wire (m := m u) (.inr ((j u,w),i))).val) := by
  have b := (Count.const k x (finFunctionFinEquiv w).val).add
    ((Count.const k x (2^d)).mul idx)
  have a := vars.add ((Count.const k x i.val).add ((Count.const k x (d+1)).mul b))
  apply a.congr
  intro u
  rfl

def sign (w : Assignment d) (r : Constraint.Row d) (yes : Bool) (a : Fin 3) : Bit :=
  match r with
  | .inl h => if h = 0 ∨ yes then 1 else 0
  | .inr i => if a = 0 then 0 else if a = 1 then neg (w i) else 1

theorem sign_eq {n p : ℕ} (t : Tests n p d) (i : Fin n) (w : Assignment d) (r : Constraint.Row d)
    (a : Fin 3) : (literal t (i,w) r a).2 = sign w r (t.accepts i w) a := by
  cases r <;> simp only [literal,sign] <;> split_ifs <;> rfl

theorem address (vars : Count k x m) (idx : Count k x (fun u => (j u).val))
    (read : ∀ i, Count k x (fun u => ((T u).address (j u) i).val))
    (test : ∀ w, Fast k x (fun u => [(T u).accepts (j u) w]))
    (w : Assignment d) (r : Constraint.Row d) (a : Fin 3) :
    Count k x (fun u => (literal (T u) (j u,w) r a).1.val) := by
  have b := aux (j := j) vars idx w
  cases r with
  | inl h =>
    by_cases z : h = 0
    · simpa [literal,z] using b 0
    apply (Count.choose (test w) (b 0) (b (Fin.last d))).congr
    intro u
    simp [literal,z]
    split <;> rfl
  | inr i =>
    by_cases z : a = 0
    · simpa [literal,z] using b i.castSucc
    by_cases o : a = 1
    · apply (read i).congr
      intro u
      subst a
      rfl
    simpa [literal,z,o] using b i.succ

end CubicHP.Machine.Stack.Literals
