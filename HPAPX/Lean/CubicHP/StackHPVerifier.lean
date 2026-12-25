module

public import CubicHP.StackWalkScore

/-! Single-tape polynomial-time verifier and binary value algorithm for the actual unrestricted HP task. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Walks

open Computability Polynomial BinarySource
variable {U R : Type} {k : U → R} {x : U → Tape}

theorem hp_letters {s : U → Candidate} (a : Fast k x (fun u => binary (s u))) :
    Fast k x (fun u => letters (Direction.word (s u))) :=
  a.congr fun u => (letters_word (s u)).symm

theorem test_poly : Poly hp.pair encodeBool (fun q => hp.feasible q.1.val q.2) := by
  apply Fast.poly ()
  have h := Fast.refl (fun _ => ()) hp.pair
  exact validate (y := fun u : hp.Query => u.2)
    (w := fun u : hp.Query => Direction.word u.1.val) h.second
    (word_size (hp_letters (s := fun u : hp.Query => u.1.val) h.first))

theorem value_poly : Poly (fun q : hp.Feasible => hp.pair q.val) encodeNat
    (fun q => hp.value q.val.1.val q.val.2) := by
  apply Fast.poly ()
  have h := Fast.refl (fun _ => ()) (fun q : hp.Feasible => hp.pair q.val)
  let w := fun q : hp.Feasible => Direction.word q.val.1.val
  have d : ∀ q : hp.Feasible, ∃ f, Direction.decode (w q) q.val.2 = some f :=
    fun q => Direction.decoded q.property
  choose f eq using d
  have v : Access (fun _ => ()) _ f :=
    access (y := fun q : hp.Feasible => q.val.2) h.second eq
  have a := score (hp_letters (s := fun q : hp.Feasible => q.val.1.val) h.first) v
  apply a.binary.congr
  intro q
  change encodeNat (f q).score = encodeNat
    (((Direction.decode (w q) q.val.2).map Fold.score).getD 0)
  rw [eq]
  rfl

noncomputable def verifier : hp.Verifier where
  bound := C 3 * X
  short s y h := by
    have a := Direction.bounded (Direction.word s.val) y h
    apply a.trans
    simp only [Direction.word,List.length_map,eval_mul,eval_C,eval_X]
    exact Nat.mul_le_mul_left 3 (Nat.sub_le _ _)
  test := test_poly
  score := value_poly

theorem verification : Nonempty hp.Verifier := ⟨verifier⟩

end CubicHP.Machine.Stack.Walks
