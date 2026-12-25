module

public import FccHP.ClauseRows

/-! The three coordinate tables for variable, literal and filler rows. -/
@[expose] public section
namespace FccHP.Clause
variable {v l B : ℕ} {F : Formula v l} {x y : Occ l} {a : Fin v → Bool}

@[simp] theorem choice_0 (F : Formula v l) (x : Occ l) (b : Bool) :
    scheme F (choice x b) 0 = pair l (.inl x) := by
  simp [scheme,choice,data]

@[simp] theorem choice_1 (F : Formula v l) (x : Occ l) (b : Bool) :
    scheme F (choice x b) 1 = pair l (.inl (dest F x b)) := by
  simp [scheme,choice,data]

@[simp] theorem choice_2 (F : Formula v l) (x : Occ l) (b : Bool) :
    scheme F (choice x b) 2 = alt l (x,!b) := by
  simp [scheme,choice,data]

@[simp] theorem special_0 (F : Formula v l) (x : Occ l) :
    scheme F (special x) 0 = pair l (.inr (x.1,0)) := by
  simp [scheme,special,data]

@[simp] theorem special_1 (F : Formula v l) (x : Occ l) :
    scheme F (special x) 1 = pair l (.inr (x.1,0)) := by
  simp [scheme,special,data]

@[simp] theorem special_2 (F : Formula v l) (x : Occ l) :
    scheme F (special x) 2 = alt l (x,F.sign x) := by
  simp [scheme,special,data]

@[simp] theorem fill_0 (F : Formula v l) (x : Occ l) (d b : Bool) :
    scheme F (fill x d b) 0 = pair l (.inr (x.1,slot d)) := by
  simp [scheme,fill,data]

@[simp] theorem fill_1 (F : Formula v l) (x : Occ l) (d b : Bool) :
    scheme F (fill x d b) 1 = pair l (.inr (x.1,slot d)) := by
  simp [scheme,fill,data]

@[simp] theorem fill_2 (F : Formula v l) (x : Occ l) (d b : Bool) :
    scheme F (fill x d b) 2 = alt l (x,b) := by
  simp [scheme,fill,data]

@[simp] theorem choice_eq {b c : Bool} : choice x b = choice y c ↔ x = y ∧ b = c := by
  simp [choice]

@[simp] theorem choice_ne_special (x y : Occ l) (b : Bool) : choice x b ≠ special y := by
  simp [choice,special]

@[simp] theorem slot_eq {b c : Bool} : slot b = slot c ↔ b = c := slot_inj.eq_iff

end FccHP.Clause
