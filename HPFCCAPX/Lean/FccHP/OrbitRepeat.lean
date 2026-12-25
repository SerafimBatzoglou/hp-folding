module

public import FccHP.OrbitProcess

/-! Apply a single total polynomial-time machine a variable number of times. Correctness is needed only on the intermediate payloads. -/
@[expose] public section
namespace FccHP.Orbit
open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons stepsTo_trans stepsTo_cons_inv)
open Source (Device Symbol Config)
open Format (Data)
variable {D : Device} {i j n k m t : ℕ} {u v a : Data}

variable {X : Type} {f : Data → Data}

namespace Process
variable (P : Process X)

def updates (f : Data → Data) :=
  ∀ x i, i < P.rounds x → f (P.data x i) = P.data x (i+1)

theorem round (tm : TM0ComputableInPolyTime id id f) (e : P.updates f) :
    Nonempty P.plan.Round := by
  obtain ⟨b⟩ := Keep.right tm
  obtain ⟨c⟩ := writer 1
  let r := fun z : P.plan.Point => (Format.unaries (P.rounds z.1-z.2.val),P.data z.1 z.2.val)
  refine ⟨Keep.retype (b.comp c) r (fun _ => rfl) ?_⟩
  rintro ⟨x,i⟩
  change advance 1 (Format.unaries (P.rounds x-i.val),f (P.data x i.val)) =
    frame (P.payload x) (P.rounds x) (i.val+1)
  rw [advance,framing,e x i.val i.isLt]
  simp only [show (Format.unaries (P.rounds x-i.val)).length = P.rounds x-i.val+1
    from Format.length_nat _,Nat.add_sub_cancel,Nat.sub_sub]

theorem result : Nonempty (TM0ComputableInPolyTime P.plan.last id P.value) := by
  let r := fun x => (Format.unaries (P.rounds x-P.rounds x),P.value x)
  exact ⟨Keep.retype Stream.second.machine r (fun _ => rfl) (fun _ => rfl)⟩

theorem iterate (tm : TM0ComputableInPolyTime id id f) (e : P.updates f) :
    Nonempty (TM0ComputableInPolyTime P.src id P.value) := by
  obtain ⟨p⟩ := P.start
  obtain ⟨q⟩ := P.round tm e
  obtain ⟨z⟩ := P.result
  let m : TM0ComputableInPolyTime P.src P.plan.last id :=
    Keep.retype (P.plan.machine p q) id (fun _ => rfl) (fun _ => rfl)
  exact ⟨m.comp z⟩

end Process
end FccHP.Orbit
