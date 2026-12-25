module

public import FccHP.SourceState

/-! Broadcast the old head symbol and state. A single nearby cell supplies the other input to each update. -/
@[expose] public section
namespace FccHP.Source
open Turing TM0 NPComplete.CookLevin
open Format (Data)
variable {u a : Data} {m n t k : ℕ} {X Y : Type}

variable (D : Device)

def action (x : Cell D) := D.M x.1.val x.2

def shift (x : Cell D) : ℤ :=
  match action D x with
  | some (_, .move .left) => -1
  | some (_, .move .right) => 1
  | _ => 0

def localRule (atHead : Bool) (x y : Cell D) : Cell D :=
  match action D x with
  | none => (x.1,y.2)
  | some (q,.move _) => (restrict D q,y.2)
  | some (q,.write z) => (restrict D q,if atHead then z else y.2)

theorem unit (x : Cell D) : -1 ≤ shift D x ∧ shift D x ≤ 1 := by
  unfold shift
  split <;> decide

theorem motion (c : Config D) (p : c.q ∈ D.S) (i : ℤ) :
    observe D (tick D c) i =
      localRule D (decide (i = 0)) (observe D c 0)
        (observe D c (i + shift D (observe D c 0))) := by
  obtain ⟨q,T⟩ := c
  change q ∈ D.S at p
  simp only [tick,step,observe,Tape.nth_zero,shift,localRule,action,restrict_ok D q p]
  cases D.M q T.head with
  | none => simp
  | some v =>
    rcases v with ⟨q',cmd⟩
    cases cmd with
    | write z => simp
    | move d => cases d <;> simp [sub_eq_add_neg]

theorem initial_right (l : Data) (i : ℕ) :
    (Tape.mk₁ (tapeSymbols l)).nth (i:ℤ) = l[i]? := by
  simp [Tape.mk₁,Tape.mk₂,ListBlank.nth_mk,List.getI_eq_getElem?_getD,tapeSymbols]
  cases l[i]? <;> rfl

theorem initial_left (l : Data) (i : ℤ) (h : i < 0) :
    (Tape.mk₁ (tapeSymbols l)).nth i = none := by
  obtain ⟨n,eq⟩ : ∃ n : ℕ, i = -((n+1:ℕ):ℤ) := ⟨(-i-1).toNat,by omega⟩
  rw [eq]
  change (ListBlank.mk ([] : List Symbol)).nth n = none
  simp [ListBlank.nth_mk,List.getI_eq_getElem?_getD]
  rfl

end FccHP.Source
