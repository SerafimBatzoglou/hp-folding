module
public import TriAPX.LetterTime

/-! Generate the literal binary sequence. The algorithm tabulates
each output bit, with no run-length encoding at the boundary. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack

def digit {α : Type} [Fintype α] (B : Spelling α) (i : Fin B.width) : Fin 2 :=
  if B.letter i.val = .H then 1 else 0

theorem digits {α : Type} [Fintype α] (B : Spelling α) :
    List.ofFn (digit B) = Binary.bits B.word := by
  apply List.ext_getElem
  · rw [List.length_ofFn,Binary.length,B.length]
  intro i h g
  simp only [List.getElem_ofFn,digit,Binary.bits,Spelling.word,List.getElem_map,List.getElem_range]

variable {U R : Type} {k : U → R} {x : U → Tape}
  {A : U → Type} [∀ u, Fintype (A u)] {B : ∀ u, Triples (A u)}

theorem Scan.write (h : Scan k x B) :
    Fast k x (fun u => binary (Binary.bits (B u).word)) := by
  have e : Fast k x (fun u => binary (List.ofFn (digit (B u).spelling))) := by
    apply Fast.assignment h.width
    intro W f z j src idx
    have t := (h.pull src).letter idx
    intro g s
    apply (t.run.guard (s 1) (s 0)).congr
    intro w
    simp only [digit,decide_eq_true_eq]
    split <;> rfl
  exact e.congr fun _ => congrArg binary (digits _)

end TriAPX.Program
