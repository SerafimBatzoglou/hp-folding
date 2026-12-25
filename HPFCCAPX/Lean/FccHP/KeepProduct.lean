module

public import FccHP.KeepPair

/-! Swap a raw pair and evaluate either component. Pair arbitrary polynomial-time functions on a common input. -/
@[expose] public section
namespace FccHP.Keep
open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons stepsTo_trans stepsTo_cons_inv)
open Source (Device Symbol Config)
open Format (Data)
variable {D : Device} {i j n k m t : ℕ} {u v a : Data}

open Series
open FccHP.Machine (pair)

variable {f g : Data → Data}

theorem swap : Nonempty (TM0ComputableInPolyTime pair pair Prod.swap) := by
  obtain ⟨p⟩ := Series.machine (F := fun x => pairBits x.2 x.1)
    (framed home true (raw home false)) (by decide) (by decide)
  exact ⟨retype p id (fun _ => rfl) (fun _ => rfl)⟩

theorem left (tm : TM0ComputableInPolyTime id id f) :
    Nonempty (TM0ComputableInPolyTime pair pair (fun x => (f x.1,x.2))) := by
  obtain ⟨s⟩ := swap
  obtain ⟨r⟩ := right tm
  exact ⟨(s.comp r).comp s⟩

theorem both (a : TM0ComputableInPolyTime id id f) (b : TM0ComputableInPolyTime id id g) :
    Nonempty (TM0ComputableInPolyTime id pair (fun x => (f x,g x))) := by
  obtain ⟨s⟩ := retain b
  obtain ⟨r⟩ := left a
  exact ⟨s.comp r⟩
end FccHP.Keep
