module

public import FccHP.FinishRun

/-! Strip two framing symbols after a binary producer, yielding its exact raw output. -/
@[expose] public section
namespace FccHP.Finish
open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons stepsTo_trans)

def tail (u : Data) (b : Bool) := u ++ [b]

def frame (u : Data) := tail (tail u false) true

theorem length (u : Data) : (frame u).length = u.length+2 := by
  simp [frame,tail]

theorem ends (u : Data) : ∃ l, frame u = l ++ [true] := ⟨_,rfl⟩

noncomputable def erase {X : Type} (g : X → Data) (b : Bool) :
    TM0ComputableInPolyTime (fun x => tail (g x) b) g id where
  Λ := Phase
  M := trim
  S := Finset.univ
  supports := ⟨Finset.mem_univ _,fun _ _ => Finset.mem_univ _⟩
  time := 3 * Polynomial.X + 2
  outputsFun x := by
    refine ⟨.stop,(g x ++ [b]).length + (2*(g x).length+2+1+1),?_,?_,?_⟩
    · simp [tail]; omega
    · change Run ⟨.seek,Tape.mk₁ (tapeSymbols (tail (g x) b))⟩
        ⟨.stop,Tape.mk₁ (tapeSymbols (g x))⟩ _
      rw [← dropTape_start,← dropTape_start]
      exact returned _ _
    · rfl

noncomputable def raw {X Y : Type} {e : X → Data} {g : Y → Data} {f : X → Y}
    (m : TM0ComputableInPolyTime e (frame ∘ g) f) :
    TM0ComputableInPolyTime e g f :=
  (m.comp (erase (fun x => tail (g x) false) true)).comp (erase g false)

end FccHP.Finish
