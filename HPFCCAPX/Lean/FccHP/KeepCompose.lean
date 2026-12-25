module

public import FccHP.KeepRemove

/-! The variable final gap is internal. Composition gives the exact, unpadded pair on every input. -/
@[expose] public section
namespace FccHP.Keep
open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons stepsTo_trans stepsTo_cons_inv)
open Source (Device Symbol Config)
open Format (Data)
variable {D : Device} {i j n k m t : ℕ} {u v a : Data}

variable {X Y B E : Type} {f : Data → Data}

/-- Change the semantic types of a machine when its bit-level inputs and outputs agree. -/
def retype {α : X → Data} {β : Y → Data} {g : X → Y} {δ : B → Data} {ε : E → Data}
    {h : B → E} (tm : TM0ComputableInPolyTime α β g)
    (r : B → X) (e : ∀ x, α (r x) = δ x) (z : ∀ x, β (g (r x)) = ε (h x)) :
    TM0ComputableInPolyTime δ ε h where
  toTM0ComputableAux := tm.toTM0ComputableAux
  time := tm.time
  outputsFun x := by
    have w := tm.outputsFun (r x)
    rw [e,z] at w
    exact w

def input (tm : TM0ComputableInPolyTime id id f) (l r : X → Data) (x : X) :=
  packet (l x) (tm.time.eval (r x).length) (r x)

theorem wrap (tm : TM0ComputableInPolyTime id id f) (l r : X → Data) :
    Nonempty (TM0ComputableInPolyTime (input tm l r) FccHP.Machine.pair
      (fun x => (l x,f (r x)))) := by
  have h (x : X) := complete tm.toTM0ComputableAux (l x) (tm.outputsFun (r x))
  choose n hn w using h
  let g := fun x => (l x,Format.unaries (n x) ++ f (r x))
  let d : TM0ComputableInPolyTime (input tm l r) FccHP.Machine.pair g := {
    Λ := Phase tm.Λ
    M := driver tm.toTM0ComputableAux
    S := states tm.toTM0ComputableAux
    supports := supports tm.toTM0ComputableAux
    time := Polynomial.C 7 * Polynomial.X + Polynomial.C 8
    outputsFun := fun x => by
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      exact w x
  }
  obtain ⟨b⟩ := decoder
  refine ⟨retype (d.comp b) id (fun _ => rfl) ?_⟩
  intro x
  simp [g,remove,strip_ok,FccHP.Machine.pair]
end FccHP.Keep
