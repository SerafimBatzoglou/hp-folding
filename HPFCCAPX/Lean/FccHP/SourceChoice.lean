module

public import FccHP.SourceLayer

/-! Compile a finite disjunction into ordinary binary gates, with a fixed order of cases. -/
@[expose] public section
namespace FccHP.Source
open Turing TM0 NPComplete.CookLevin
open Format (Data)
variable {u a : Data} {m n t k : ℕ} {X Y : Type}

open Verifier Protect

namespace Form

def anyOf (f : Y → Form X) : List Y → Form X
  | [] => .lit false
  | y::l => .bin (· || ·) (f y) (anyOf f l)

theorem any_spec (f : Y → Form X) (l : List Y) (v : X → Bool) :
    (anyOf f l).value v = true ↔ ∃ y ∈ l, (f y).value v = true := by
  induction l with
  | nil => simp [anyOf,value]
  | cons y l ih =>
    simp [anyOf,value,ih]

theorem any_size (f : Y → Form X) (l : List Y) (h : ∀ y, (f y).cost ≤ k) :
    (anyOf f l).cost ≤ 1 + l.length*(k+1) := by
  induction l with
  | nil => simp [anyOf,cost]
  | cons y l ih =>
    rw [anyOf,cost,List.length_cons,Nat.succ_mul]
    have := h y
    omega

def someOf (idx : Y ≃ Fin n) (f : Y → Form X) :=
  anyOf (f ∘ idx.symm) (List.finRange n)

theorem some_spec (idx : Y ≃ Fin n) (f : Y → Form X) (v : X → Bool) :
    (someOf idx f).value v = true ↔ ∃ y, (f y).value v = true := by
  rw [someOf,any_spec]
  constructor
  · rintro ⟨j,_,h⟩
    exact ⟨idx.symm j,h⟩
  rintro ⟨y,h⟩
  exact ⟨idx y,by simp,by simpa⟩

theorem some_size (idx : Y ≃ Fin n) (f : Y → Form X) (h : ∀ y, (f y).cost ≤ k) :
    (someOf idx f).cost ≤ 1 + n*(k+1) := by
  simpa only [someOf,List.length_finRange] using
    any_size (f ∘ idx.symm) (List.finRange n) (fun i => h _)

end Form

end FccHP.Source
