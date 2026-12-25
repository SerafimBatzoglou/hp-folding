module

public import FccHP.KeepProduct

/-! Produce the actual source description and retain the proposed fold for decoding. -/
@[expose] public section
namespace FccHP.Keep
open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons stepsTo_trans stepsTo_cons_inv)
open Source (Device Symbol Config)
open Format (Data)
variable {D : Device} {i j n k m t : ℕ} {u v a : Data}

open FccHP.Machine (pair)

variable {P : Source.Problem} (A : Source.Algorithm P)

noncomputable def description (u : Data) := (A.input u).pack

theorem source :
    Nonempty (TM0ComputableInPolyTime id id (description A)) := by
  obtain ⟨a⟩ := retain A.runtime
  obtain ⟨b⟩ := Net.machine A
  exact ⟨retype (a.comp b) id (fun _ => rfl) (fun u => Net.correct A u)⟩

theorem withFold :
    Nonempty (TM0ComputableInPolyTime pair pair (fun x => (description A x.1,x.2))) := by
  obtain ⟨d⟩ := source A
  exact left d

theorem endPoints {R : ℚ} (v : 1 < R)
    (word : TM0ComputableInPolyTime id id (Format.instanceMap A.lower v))
    (decode : TM0ComputableInPolyTime pair id
      (fun x => Format.solutionMap A.lower v x.1 x.2)) :
    Nonempty (Stream.Realization A v) := by
  obtain ⟨a⟩ := source A
  obtain ⟨g⟩ := withFold A
  refine ⟨⟨_,_,a.comp word,(g.comp decode).comp Stream.restore,?_⟩⟩
  intro u h
  exact ⟨rfl,fun y => Stream.final_pass A v h y⟩
end FccHP.Keep
