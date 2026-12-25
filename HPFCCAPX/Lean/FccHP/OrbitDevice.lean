module

public import FccHP.KeepSource

/-! An iteration controller for arbitrary polynomial-time string transformations. One bit controls continuation and is erased before dispatch. -/
@[expose] public section
namespace FccHP.Orbit
open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons stepsTo_trans stepsTo_cons_inv)
open Source (Device Symbol Config)
open Format (Data)
variable {D : Device} {i j n k m t : ℕ} {u v a : Data}

inductive Phase (Λ : Type) where
  | test | start | finish | run (q : Λ) | stop
  deriving DecidableEq

instance {Λ : Type} : Inhabited (Phase Λ) := ⟨.test⟩

def loop (D : Device) : TM0.Machine Symbol (Phase D.Λ)
  | .test, b => some (if b = some true then .start else .finish,.write none)
  | .start, _ => some (.run default,.move .right)
  | .finish, _ => some (.stop,.move .right)
  | .run q, b =>
    match D.M q b with
    | some (q',s) => some (.run q',s)
    | none => some (.test,.write b)
  | .stop, _ => none

def states (D : Device) : Finset (Phase D.Λ) :=
  {.test,.start,.finish,.stop} ∪ D.S.image .run

theorem supports (D : Device) : Supports (loop D) ↑(states D) := by
  constructor
  · change Phase.test ∈ states D
    simp [states]
  intro s b q z h e
  have f : (default : D.Λ) ∈ D.S := D.supports.1
  cases s with
  | run r =>
    have hr : r ∈ D.S := by simpa [states] using e
    cases g : D.M r b with
    | none => simp [loop,g] at h; rw [← h.1]; simp [states]
    | some w =>
      obtain ⟨y,l⟩ := w
      have hy : y ∈ D.S := D.supports.2 g hr
      simp [loop,g] at h
      rw [← h.1]
      simp [states,hy]
  | test => by_cases t : b = some true <;> simp [loop,t] at h <;> rw [← h.1] <;> simp [states]
  | stop => cases h
  | _ => simp only [loop] at h; cases h; simp [states,f]

def control (D : Device) : Device where
  Λ := Phase D.Λ
  M := loop D
  S := states D
  supports := supports D

abbrev Run (D : Device) := StepsTo (step (loop D))
end FccHP.Orbit
