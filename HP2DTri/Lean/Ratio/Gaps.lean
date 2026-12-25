module
public import Ratio.Model

/-! Gap words. Zero means consecutive H's, short means exactly one P,
long means any length from two onwards. -/
@[expose] public section
namespace Ratio
open Letter

inductive Flag where
  | zero
  | short
  | long
  deriving DecidableEq, Repr

def flag : ℕ → Flag
  | 0 => .zero
  | 1 => .short
  | _+2 => .long

abbrev Flags := List Flag

def polar : ℕ → Word → Word
  | 0, w => w
  | n+1, w => P :: polar n w

def after : List ℕ → ℕ → Word
  | [], r => polar r []
  | n::ns, r => polar n (H :: after ns r)

def spell (l : ℕ) (ns : List ℕ) (r : ℕ) : Word := polar l (H :: after ns r)

theorem parse (w : Word) :
    (∃ l, w = polar l []) ∨ ∃ l ns r, w = spell l ns r := by
  induction w with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons x w ih =>
    rcases ih with ⟨l,rfl⟩ | ⟨l,ns,r,rfl⟩ <;> cases x
    · exact Or.inr ⟨0,[],l,rfl⟩
    · exact Or.inl ⟨l+1,rfl⟩
    · exact Or.inr ⟨0,l::ns,r,rfl⟩
    · exact Or.inr ⟨l+1,ns,r,rfl⟩

@[simp] theorem polar_count (l : ℕ) (w : Word) : (polar l w).count H = w.count H := by
  induction l <;> simp_all [polar]

@[simp] theorem after_count (ns : List ℕ) (r : ℕ) : (after ns r).count H = ns.length := by
  induction ns <;> simp_all [after]

@[simp] theorem spell_count (l : ℕ) (ns : List ℕ) (r : ℕ) :
    (spell l ns r).count H = ns.length + 1 := by simp [spell]

def tag : Flags → Bool
  | .zero::_ => false
  | _ => true

def price : Flag → Bool → ℤ
  | .zero, p => if p then 3 else 4
  | .short, _ => 4
  | .long, _ => 3

def budget : Flags → ℤ
  | [] => 0
  | k::t => price k (tag t) + budget t

def left : Flags → ℤ
  | [] => 0
  | k::t => if tag (k::t) then 1 else 0

def right : Flags → ℤ
  | [] => 0
  | [k] => left [k]
  | _::k::t => right (k::t)

theorem price_ge (k : Flag) (p : Bool) : 3 ≤ price k p := by
  cases k <;> cases p <;> decide

theorem budget_ge (w : Flags) : 3 * (w.length : ℤ) ≤ budget w := by
  induction w with
  | nil => simp [budget]
  | cons k t ih =>
    rw [budget,List.length_cons]
    have := price_ge k (tag t)
    omega

theorem left_ge (w : Flags) : 0 ≤ left w := by
  cases w with
  | nil => decide
  | cons k t => cases k <;> simp [left,tag]

theorem right_ge (w : Flags) : 0 ≤ right w := by
  induction w with
  | nil => decide
  | cons k t ih =>
    cases t with
    | nil => exact left_ge [k]
    | cons => exact ih

end Ratio
