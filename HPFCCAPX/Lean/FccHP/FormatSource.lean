module

public import FccHP.FormatTarget

/-! Check feasibility locally. The global baseline factor is a semantic guarantee of the source algorithm. -/
@[expose] public section
namespace FccHP.Format
open Verifier Protect Valuation Threshold
variable {X Y : Type} {n t m : ℕ}

def admitted (x : Input) := 0 < x.t ∧ x.obj.circuit.accept x.baseline = true

instance (x : Input) : Decidable (admitted x) := by unfold admitted; infer_instance

abbrev Source := {x : Input // admitted x}

def validate (u : Data) : Option Source := do
  let x ← Input.parse u
  if h : admitted x then some ⟨x,h⟩ else none

theorem validate_iff (u : Data) (s : Source) : validate u = some s ↔ u = s.val.pack := by
  constructor
  · intro h
    obtain ⟨x,e,p⟩ := Option.bind_eq_some_iff.mp h
    split at p
    · cases p
      exact (Input.parse_iff _ _).mp e
    contradiction
  rintro rfl
  simp [validate,Input.parse_pack,s.property]

namespace Source
variable (s : Source)

def value (a : Data) : Option ℕ := do
  let w ← get s.val.t a
  if s.val.obj.circuit.accept w then some (s.val.obj.value w) else none

theorem value_iff (a : Data) (k : ℕ) : s.value a = some k ↔
    ∃ w, a = List.ofFn w ∧ s.val.obj.circuit.accept w = true ∧ s.val.obj.value w = k := by
  simp only [value,Option.bind_eq_bind,Option.bind_eq_some_iff,get_iff]
  apply exists_congr
  intro w
  cases h : s.val.obj.circuit.accept w <;> simp

def guarantee (b : ℕ) := ∀ y, s.val.obj.circuit.accept y = true →
  s.val.mode.near b (s.val.obj.value s.val.baseline) (s.val.obj.value y)

end Source

end FccHP.Format
