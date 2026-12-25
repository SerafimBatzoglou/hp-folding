module

public import CubicHP.StackUnionAnswers

/-! Lift a table program to optional data, returning no rows when the validity bit is false. -/
@[expose] public section
namespace CubicHP.Machine.Stack

variable {U R : Type} {k : U → R} {x : U → Tape} {α : U → Type}

def optionBits {B : Type} (encode : B → Tape) (a : Option B) : Tape :=
  a.isSome :: ((a.map encode).getD [])

def optionList {B C : Type} (g : B → List C) (a : Option B) := (a.map g).getD []

theorem Table.optional {encode : ∀ u, α u → Tape} {a : ∀ u, Option (α u)}
    {g : ∀ u, α u → List Tape}
    (m : Fast k x (fun u => optionBits (encode u) (a u)))
    (h : ∀ (V : Type) (f : V → U) (v : ∀ i, α (f i)),
      Fast (fun i => k (f i)) (fun i => x (f i)) (fun i => encode (f i) (v i)) →
      Table (fun i => k (f i)) (fun i => x (f i)) (fun i => g (f i) (v i))) :
    Table k x (fun u => optionList (g u) (a u)) := by
  have t : Fast k x (fun u => [(a u).isSome]) :=
    (m.inspect (fun b => b.getD false)).congr fun _ => rfl
  apply t.branch
  · let V := {u // (a u).isSome = true}
    let v := fun i : V => (a i.val).get i.property
    have eq (i : V) : a i.val = some (v i) := (Option.some_get i.property).symm
    have b : Fast (fun i : V => k i.val) (fun i => x i.val)
        (fun i => encode i.val (v i)) := by
      apply (m.tail.pull Subtype.val).congr
      intro i
      rw [eq]
      rfl
    apply Fast.congr (h V Subtype.val v b)
    intro i
    dsimp only
    rw [eq]
    rfl
  · apply (Fast.const _ _ (tableBits [])).congr
    intro i
    have e : a i.val = none := by
      have z := i.property
      cases q : a i.val <;> simp [q] at z ⊢
    dsimp only
    rw [e]
    rfl

end CubicHP.Machine.Stack
