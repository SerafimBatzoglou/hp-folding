module
public import TriAPX.VerifierBits

/-! Give every short string score one, and score two exactly to a
nonempty string carrying a verified witness after its first bit. -/
@[expose] public section
namespace TriAPX.Decision.Verifier
open NPComplete.CookLevin CubicHP.Machine CubicHP.Machine.Stack CubicHP.BinarySource
variable {α : Type} {enc : α → Tape} {L : α → Prop} (V : Verifier enc L)

def accepts (s y : Candidate) :=
  decide (0 < (binary y).length) && V.run (binary s) (binary y).tail

def task : Task where
  valid s := ∃ x, enc x = binary s
  feasible s y := decide ((binary y).length ≤ V.bound.eval (binary s).length + 1)
  value s y := if V.accepts s y then 2 else 1
  maximize := true

def input (x : α) : V.task.Input :=
  ⟨digits (enc x),x,(binary_digits _).symm⟩

theorem encodes (x : α) : V.task.enc (V.input x) = enc x := binary_digits _

theorem test : Poly V.task.pair Computability.encodeBool
    (fun q => V.task.feasible q.1.val q.2) := by
  apply poly_iff.mpr
  have both := Fast.refl (fun _ => ()) V.task.pair
  exact (Count.len both.second).le (((Count.len both.first).eval V.bound).succ)

theorem accepted : Fast (fun _ => ()) V.task.pair
    (fun q => [V.accepts q.1.val q.2]) := by
  have both := Fast.refl (fun _ => ()) V.task.pair
  have flags := (Count.len both.second).pos
  apply flags.andBits
  choose original eq using fun i : V.task.Input => i.property
  let f := fun q : V.task.Query => (original q.1,(binary q.2).tail)
  have code : Fast (fun _ => ()) V.task.pair
      (fun q => pairBits (enc (f q).1) (f q).2) := by
    apply (both.first.pair both.second.tail).congr
    intro q
    simp only [Task.enc,f,eq]
  have a := Fast.call (v := f) code V.time
  exact a.congr (fun q => by simp only [f,eq]; rfl)

theorem score : Poly (fun q : V.task.Feasible => V.task.pair q.val)
    Computability.encodeNat (fun q => V.task.value q.val.1.val q.val.2) := by
  apply poly_iff.mpr
  apply (V.accepted.guard (Fast.const _ _ (Computability.encodeNat 2))
    (Fast.const _ _ (Computability.encodeNat 1))).pull Subtype.val |>.congr
  intro u
  simp only [task]
  split <;> rfl

noncomputable def algorithm : V.task.Approximation where
  bound := V.bound + 1
  short := by
    intro x y h
    simpa only [task,decide_eq_true_eq,binary_length,Polynomial.eval_add,
      Polynomial.eval_one] using h
  test := V.test
  score := V.score
  B := 2
  pos := by decide
  seed _ := []
  time := poly_iff.mpr (Fast.const _ _ [])
  good := by
    intro x
    constructor
    · exact decide_eq_true (Nat.zero_le _)
    intro y _
    change 1 * (if V.accepts x.val y then 2 else 1) ≤ 2 * 1
    split <;> decide

end TriAPX.Decision.Verifier
