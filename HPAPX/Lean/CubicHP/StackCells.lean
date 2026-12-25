module

public import CubicHP.StackTable

/-! Canonical finite representatives of tape halves remove only exterior blank cells. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Simulate

open Sim NPComplete.CookLevin
open Turing (ListBlank BlankExtends BlankRel)

abbrev Cells := List Symbol

def Clean (x : Cells) := x.getLast? ≠ some none

theorem clean_nil : Clean [] := by unfold Clean; decide +kernel

theorem clean_input (x : Tape) : Clean (tapeSymbols x) := by
  simp [Clean,tapeSymbols,List.getLast?_map]

theorem Clean.tail {x : Cells} (h : Clean x) : Clean x.tail := by
  cases x with
  | nil => exact clean_nil
  | cons a l =>
    cases l with
    | nil => exact clean_nil
    | cons b r => simpa [Clean] using h

theorem Clean.same {x y : Cells} (h : Clean y) (e : BlankExtends x y) : x = y := by
  obtain ⟨n,rfl⟩ := e
  cases n with
  | zero => simp
  | succ n => simp [Clean,List.replicate_succ',default] at h

theorem Clean.unique {x y : Cells} (a : Clean x) (b : Clean y)
    (e : ListBlank.mk x = ListBlank.mk y) : x = y := by
  have h : BlankRel x y := Quotient.exact' e
  exact h.elim b.same (fun z => (a.same z).symm)

def add (a : Symbol) (x : Cells) : Cells := if x = [] ∧ a = none then [] else a::x

theorem add_clean {x : Cells} (h : Clean x) (a : Symbol) : Clean (add a x) := by
  cases x with
  | nil => cases a <;> simp [add,Clean]
  | cons b r => simpa [add,Clean] using h

theorem add_size (x : Cells) (a : Symbol) : (add a x).length ≤ x.length+1 := by
  unfold add
  split <;> simp

theorem add_mk (a : Symbol) (x : Cells) :
    ListBlank.mk (add a x) = ListBlank.cons a (ListBlank.mk x) := by
  rw [ListBlank.cons_mk,add]
  split
  next h =>
    obtain ⟨rfl,rfl⟩ := h
    exact Quotient.sound' (Or.inl ⟨1,rfl⟩)
  next => rfl

end CubicHP.Machine.Stack.Simulate
