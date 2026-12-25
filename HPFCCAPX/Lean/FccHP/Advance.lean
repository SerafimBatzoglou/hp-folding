module

public import FccHP.ProbeSite

/-! Compute offsets in the expanded word without allocating spacer
strings, alternating arms or the word itself. -/
@[expose] public section
namespace FccHP
open Alphabet
variable {w : Word} {q k M o n m : ℕ} {L : Alphabet q k M}
  {i j : Idx w} {a t : Tag q} {xs ys : List (Tag q)} {v : ℕ × ℕ}

def Alphabet.sizeOfStrand (L : Alphabet q k M) (xs : List (Tag q)) :=
  (xs.map L.visitSize).sum

theorem Alphabet.sizeOfStrand_eq (L : Alphabet q k M) (xs : List (Tag q)) :
    L.sizeOfStrand xs = (L.strand xs).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [strand_cons,List.length_append,← ih,← visitSize_eq]
    simp [sizeOfStrand]

def Alphabet.sizeOfAssembly (L : Alphabet q k M) (d : ℕ) (ss : List (List (Tag q))) :=
  (ss.map L.sizeOfStrand).sum + (ss.length-1)*d

theorem Alphabet.sizeOfAssembly_eq (L : Alphabet q k M) (d : ℕ) (ss : List (List (Tag q))) :
    L.sizeOfAssembly d ss = (L.assemble d ss).length := by
  rw [assemble_length,sizeOfAssembly]
  have eq : L.sizeOfStrand = fun xs => (L.strand xs).length := funext L.sizeOfStrand_eq
  rw [eq]

def advance (d : ℕ) : {n : ℕ} → ℕ → (Fin n → ℕ) → Fin n → ℕ
  | 0, _, _, i => i.elim0
  | _+1, o, f, i => Fin.cases o (advance d (o+f 0+d) (fun j => f j.succ)) i

theorem advance_eq (d o : ℕ) (parts : Fin n → Word) (i : Fin n) :
    advance d o (fun j => (parts j).length) i = offsets d o parts i := by
  induction n generalizing o with
  | zero => exact i.elim0
  | succ n ih =>
    rw [advance,offsets]
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih _ (fun u => parts u.succ) j

end FccHP
