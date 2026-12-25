module

public import FccHP.KeepCompose

/-! Polynomial time is closed under retaining the input and applying a transducer to the second component. -/
@[expose] public section
namespace FccHP.Keep
open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons stepsTo_trans stepsTo_cons_inv)
open Source (Device Symbol Config)
open Format (Data)
variable {D : Device} {i j n k m t : ℕ} {u v a : Data}

open Series

variable {f : Data → Data}

theorem retain (tm : TM0ComputableInPolyTime id id f) :
    Nonempty (TM0ComputableInPolyTime id FccHP.Machine.pair (fun x => (x,f x))) := by
  obtain ⟨p⟩ := Series.compile
    (F := fun x => packet x.2 (tm.time.eval x.2.length) x.2)
    (prepare home true tm.time) (by decide) (by decide)
  let start : TM0ComputableInPolyTime id (input tm id id) id :=
    retype p.unary id (fun _ => rfl) (fun _ => rfl)
  obtain ⟨endRun⟩ := wrap tm id id
  exact ⟨start.comp endRun⟩

theorem right (tm : TM0ComputableInPolyTime id id f) :
    Nonempty (TM0ComputableInPolyTime FccHP.Machine.pair FccHP.Machine.pair
      (fun x => (x.1,f x.2))) := by
  obtain ⟨p⟩ := Series.machine
    (F := fun x => packet x.1 (tm.time.eval x.2.length) x.2)
    (prepare home false tm.time) (by decide) (by decide)
  let start : TM0ComputableInPolyTime FccHP.Machine.pair (input tm Prod.fst Prod.snd) id :=
    retype p id (fun _ => rfl) (fun _ => rfl)
  obtain ⟨endRun⟩ := wrap tm (Prod.fst (α := Data) (β := Data)) Prod.snd
  exact ⟨start.comp endRun⟩
end FccHP.Keep
