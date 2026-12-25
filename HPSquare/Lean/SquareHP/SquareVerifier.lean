module

public import SquareHP.PlaneTest

/-! Single-tape polynomial-time feasibility and scoring for the
    binary square objective, including malformed answers. -/
@[expose] public section
namespace SquareHP.Binary.Machines
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.BinarySource
open Computability Polynomial

theorem lift_bits (c : Candidate) : liftWord (word c) = CubicHP.Direction.word c := by
  induction c with
  | nil => rfl
  | cons u c ih =>
    simp only [liftWord,word,CubicHP.Direction.word,List.map_cons] at ih ⊢
    rw [ih]
    split <;> rfl

theorem hp_letters {U R : Type} {k : U → R} {x : U → Tape} {c : U → Candidate}
    (a : Fast k x (fun u => binary (c u))) :
    Fast k x (fun u => Walks.letters (liftWord (word (c u)))) :=
  (Walks.hp_letters a).congr fun u => by rw [lift_bits]

theorem test_poly : Poly task.pair encodeBool (fun q => task.feasible q.1.val q.2) := by
  apply Fast.poly ()
  have h := Fast.refl (fun _ => ()) task.pair
  exact validate (y := fun u : task.Query => u.2)
    (w := fun u : task.Query => word u.1.val) h.second
    (Walks.word_size (hp_letters (c := fun u : task.Query => u.1.val) h.first))

theorem value_poly : Poly (fun q : task.Feasible => task.pair q.val) encodeNat
    (fun q => task.value q.val.1.val q.val.2) := by
  apply Fast.poly ()
  have h := Fast.refl (fun _ => ()) (fun q : task.Feasible => task.pair q.val)
  let w := fun q : task.Feasible => word q.val.1.val
  have d : ∀ q : task.Feasible, ∃ f, decode (w q) q.val.2 = some f :=
    fun q => decoded q.property
  choose f eq using d
  have ok (q : task.Feasible) := success (eq q)
  choose g eg e lowerEq using ok
  have v : Walks.Access (fun _ => ()) _ g :=
    Walks.access (y := fun q : task.Feasible => q.val.2) h.second eg
  have a := Walks.score (hp_letters (c := fun q : task.Feasible => q.val.1.val) h.first) v
  apply a.binary.congr
  intro q
  change encodeNat (g q).score = encodeNat (((decode (w q) q.val.2).map Fold.score).getD 0)
  rw [eq,lowerEq,← lower_score (g q) (e q)]
  rfl

noncomputable def verifier : task.Verifier where
  bound := C 3 * X
  short s y h := by
    have a := bounded (word s.val) y h
    apply a.trans
    simp only [word,List.length_map,eval_mul,eval_C,eval_X]
    exact Nat.mul_le_mul_left 3 (Nat.sub_le _ _)
  test := test_poly
  score := value_poly

theorem verification : Nonempty task.Verifier := ⟨verifier⟩

end SquareHP.Binary.Machines
