module
public import TriAPX.BinaryTransfer

/-! Extract an ordinary binary verifier from the TM0 definition of NP.
No injectivity assumption on the original input encoding. -/
@[expose] public section
namespace TriAPX.Decision
open NPComplete.CookLevin CubicHP.Machine CubicHP.Sim CubicHP.BinarySource

def digits (s : Tape) : Candidate := s.map finTwoEquiv.symm

@[simp] theorem binary_digits (s : Tape) : binary (digits s) = s := by
  simp [binary,digits,List.map_map,Function.comp_def]

structure Verifier {α : Type} (enc : α → Tape) (L : α → Prop) where
  bound : Polynomial ℕ
  run : Tape → Tape → Bool
  spec : ∀ x, L x ↔ ∃ w, w.length ≤ bound.eval (enc x).length ∧ run (enc x) w = true
  time : Poly (fun xw : α × Tape => pairBits (enc xw.1) xw.2)
    Computability.encodeBool (fun xw => run (enc xw.1) xw.2)

variable {α : Type} {enc : α → Tape} {L : α → Prop}

theorem verifier (h : InNP enc L) : Nonempty (Verifier enc L) := by
  obtain ⟨p,V,ok,⟨M⟩⟩ := h
  let E : Enumeration M.toTM0ComputableAux :=
    ⟨Finset.univ.toList,fun q => Finset.mem_toList.mpr (Finset.mem_univ q)⟩
  let read := fun s w : Tape =>
    (E.yes (0 : Fin 1) ((pairBits s w).map Sum.inl)
      (M.time.eval (pairBits s w).length)).run (fun _ => 0)
  have e (x : α) (w : Tape) : read (enc x) w = V x w := by
    apply E.boolean
    have eq : fill ((pairBits (enc x) w).map Sum.inl) (fun _ : Fin 1 => 0) =
        pairBits (enc x) w := by simp [fill,bit,List.map_map,Function.comp_def]
    rw [eq]
    exact M.outputsFun (x,w)
  refine ⟨⟨p,read,fun x => ?_,?_⟩⟩
  · simpa only [e] using ok x
  simp only [e]
  exact ⟨M⟩

end TriAPX.Decision
