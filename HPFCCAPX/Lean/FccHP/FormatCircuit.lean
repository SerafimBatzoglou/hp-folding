module

public import FccHP.FormatRows

/-! Reading gates checks both endpoints before admitting the circuit. -/
@[expose] public section
namespace FccHP.Format
open Verifier Protect Valuation Threshold
variable {X Y : Type} {n t m : ℕ}

abbrev Raw (t n : ℕ) := (Fin n → Wire t n) × (Fin n → Wire t n) ×
  (Fin n → Bool → Bool → Bool) × Wire t n

def raw (t n : ℕ) : Field (Raw t n) :=
  (rows (wire t n) n).prod ((rows (wire t n) n).prod ((rows truth n).prod (wire t n)))

local instance (i : Fin n) (x : Wire t n) : Decidable (earlier i x) := by
  cases x <;> unfold earlier <;> infer_instance

def ordered (a : Raw t n) : Option (Circuit t n) :=
  if h : (∀ i, earlier i (a.1 i)) ∧ (∀ i, earlier i (a.2.1 i)) then
    some ⟨a.1,a.2.1,a.2.2.1,a.2.2.2,h.1,h.2⟩
  else none

def circuit (t n : ℕ) : Field (Circuit t n) :=
  (raw t n).via (fun c => (c.left,c.right,c.op,c.out)) ordered (by
    intro c
    simp [ordered,c.left_lt,c.right_lt])

theorem length_circuit (c : Circuit t n) :
    ((circuit t n).write c).length ≤ n*(t+n) + (n*(t+n) + (n*4 + (t+n))) := by
  simp only [circuit,raw,Field.via,Field.prod,List.length_append]
  have p := length_rows (wire t n) (t+n) length_wire n
  exact Nat.add_le_add (p _) (Nat.add_le_add (p _) (Nat.add_le_add
    (length_rows truth 4 (fun x => (length_truth x).le) _ _) (length_wire _)))

abbrev Body (t n m : ℕ) := Mode × Circuit t n × (Fin m → Wire t n) × Bits t

def body (t n m : ℕ) : Field (Body t n m) :=
  sense.prod ((circuit t n).prod ((rows (wire t n) m).prod (rows bit t)))

theorem length_body (x : Body t n m) : ((body t n m).write x).length ≤
    1 + (n*(t+n) + (n*(t+n) + (n*4 + (t+n))) + (m*(t+n) + t*1)) := by
  simp only [body,Field.prod,List.length_append]
  exact Nat.add_le_add (le_refl 1) (Nat.add_le_add (length_circuit _) (Nat.add_le_add
    (length_rows _ _ length_wire _ _) (length_rows bit 1 (fun _ => le_refl 1) _ _)))

end FccHP.Format
