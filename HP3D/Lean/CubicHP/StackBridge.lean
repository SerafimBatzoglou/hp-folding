module

public import CubicHP.TrimMarker

/-! Emit arbitrary binary words on TM0 from reversed marker-terminated outputs on TM2. -/
@[expose] public section
namespace CubicHP.Machine.Bridge

open NPComplete.CookLevin Turing Trim

def padded (x : Tape) : Tape := tag (tag x)
def stackOut (x : Tape) : Tape := (padded x).reverse

variable {U V : Type} {a : U → Tape} {b : V → Tape} {f : U → V}

noncomputable def compile
    (h : TM2ComputableInPolyTime a id (fun u => stackOut (b (f u)))) :
    TM0ComputableInPolyTime a b f := by
  let d : TM0ComputableInPolyTime a (tag ∘ tag) (fun u => b (f u)) :=
    TM0ComputableInPolyTime.congr_map (eb := id)
      (f := fun u => padded (b (f u))) (fun _ => rfl)
      (TM2ComputableInPolyTime.toTM0WithRawDecoderAny h
        (decodePackedOutputListTrailingFalseComputableInPolyTime h.tm h.outputAlphabet)
        (fun u => padded (b (f u)))
        (computable_of_raw_decode_generic a padded (fun u => b (f u)) h
          (fun _ => ⟨_,rfl⟩) (by intro u; simp [padded,tag])))
  exact TM0ComputableInPolyTime.congr_map (eb := id) (f := fun u => b (f u))
    (fun _ => rfl)
    ((d.comp (remove tag)).comp (remove id))

theorem poly (h : TM2ComputableInPolyTime a id (fun u => stackOut (b (f u)))) :
    Poly a b f := ⟨compile (b := b) (f := f) h⟩

/-- Restrict the same finite stack machine to one promised input.
    Only its proof of the time bound depends on that input. -/
noncomputable def single
    (h : TM2Computable a id (fun u => stackOut (b (f u)))) (u : U) :
    TM2ComputableInPolyTime (fun _ : Unit => a u) id
      (fun _ => stackOut (b (f u))) where
  toTM2ComputableAux := h.toTM2ComputableAux
  time := Polynomial.C (h.outputsFun u).steps
  outputsFun _ := ⟨h.outputsFun u,by rw [Polynomial.eval_C]⟩

noncomputable def program (m : TM2ComputableAux Bool Bool) : TM0ComputableAux Bool :=
  let h : TM2ComputableInPolyTime (fun _ : Empty => ([] : Tape)) id
      (fun _ => stackOut []) :=
    { toTM2ComputableAux := m
      time := 0
      outputsFun := fun e => nomatch e }
  (compile (b := id) (f := fun _ : Empty => ([] : Tape)) h).toTM0ComputableAux

theorem uniform (h : TM2Computable a id (fun u => stackOut (b (f u)))) :
    Computes a b f := by
  refine ⟨{ toTM0ComputableAux := program h.toTM2ComputableAux
            outputsFun := ?_ }⟩
  intro u
  let t := single (b := b) (f := f) h u
  let c := compile (b := b) (f := fun _ : Unit => f u) t
  exact c.toTM0Computable.outputsFun ()

end CubicHP.Machine.Bridge
