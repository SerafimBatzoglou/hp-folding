module

public import FccHP.NetWriter

/-! Keep a framed copy of the input to the left of an arbitrary bounded computation. -/
@[expose] public section
namespace FccHP.Keep
open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons stepsTo_trans stepsTo_cons_inv)
open Source (Device Symbol Config)
open Format (Data)
variable {D : Device} {i j n k m t : ℕ} {u v a : Data}

inductive Phase (Λ : Type) where
  | scan | skip | erase | advance | finalMove
  | run (q : Λ)
  | mark | back | fill | rewind | stop
  deriving DecidableEq

instance {Λ : Type} : Inhabited (Phase Λ) := ⟨.scan⟩

def driver (D : Device) : TM0.Machine Symbol (Phase D.Λ)
  | .scan, some true => some (.skip,.move .right)
  | .scan, _ => some (.erase,.move .right)
  | .skip, _ => some (.scan,.move .right)
  | .erase, some true => some (.advance,.write none)
  | .erase, _ => some (.finalMove,.write none)
  | .advance, _ => some (.erase,.move .right)
  | .finalMove, _ => some (.run default,.move .right)
  | .run q, b =>
    match D.M q b with
    | some (q',s) => some (.run q',s)
    | none => some (.mark,.move .left)
  | .mark, _ => some (.back,.write (some false))
  | .back, _ => some (.fill,.move .left)
  | .fill, none => some (.back,.write (some true))
  | .fill, some _ => some (.rewind,.move .left)
  | .rewind, some _ => some (.rewind,.move .left)
  | .rewind, none => some (.stop,.move .right)
  | .stop, _ => none

abbrev Run (D : Device) := StepsTo (step (driver D))

def states (D : Device) : Finset (Phase D.Λ) :=
  {.scan,.skip,.erase,.advance,.finalMove,.mark,.back,.fill,.rewind,.stop} ∪ D.S.image .run

theorem supports (D : Device) : Supports (driver D) ↑(states D) := by
  constructor
  · change Phase.scan ∈ states D
    simp [states]
  intro s b q z h e
  have f : (default : D.Λ) ∈ D.S := D.supports.1
  cases s with
  | run r =>
    have hr : r ∈ D.S := by simpa [states] using e
    cases g : D.M r b with
    | none => simp [driver,g] at h; rw [← h.1]; simp [states]
    | some w =>
      obtain ⟨y,l⟩ := w
      have hy : y ∈ D.S := D.supports.2 g hr
      simp [driver,g] at h
      rw [← h.1]
      simp [states,hy]
  | _ =>
    have o : b = none ∨ b = some true ∨ b = some false := by cases b with
      | none => simp
      | some b => cases b <;> simp
    rcases o with rfl|rfl|rfl <;> simp only [driver] at h <;> cases h <;> simp [states,f]
end FccHP.Keep
