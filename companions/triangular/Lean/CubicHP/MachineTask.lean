module

public import CubicHP.TransferPolynomial
public import NPComplete.CookLevin.Classes

/-! Binary input, objective and approximation computations on finite-support single-tape machines. -/
@[expose] public section
namespace CubicHP.Machine

open NPComplete.CookLevin BinarySource Ratios
abbrev Tape := List Bool

def binary (x : Candidate) : Tape := x.map finTwoEquiv
def request (r : Factor) : Tape :=
  pairBits (Computability.encodeNat r.val.num.toNat) (Computability.encodeNat r.val.den)

theorem binary_inj : Function.Injective binary :=
  List.map_injective_iff.mpr finTwoEquiv.injective
@[simp] theorem binary_length (x : Candidate) : (binary x).length = x.length := by simp [binary]

theorem request_inj : Function.Injective request := by
  intro x y h
  obtain ⟨a,b⟩ := pairBits_inj h
  have u := congrArg Computability.decodeNat a
  have v := congrArg Computability.decodeNat b
  simp only [Computability.decode_encodeNat] at u v
  have l := Rat.num_pos.mpr (zero_lt_one.trans x.property)
  have r := Rat.num_pos.mpr (zero_lt_one.trans y.property)
  exact Subtype.ext (Rat.ext (by omega) v)

def Poly {X Y : Type} (input : X → Tape) (output : Y → Tape) (f : X → Y) :=
  Nonempty (TM0ComputableInPolyTime input output f)
def Computes {X Y : Type} (input : X → Tape) (output : Y → Tape) (f : X → Y) :=
  Nonempty (TM0Computable input output f)

/-- An optimization task on valid binary instances. The approximating
    algorithm is a separate witness and supplies the seed. -/
structure Task where
  valid : Candidate → Prop
  feasible : Candidate → Candidate → Bool
  value : Candidate → Candidate → ℕ
  maximize : Bool

namespace Task
variable (T : Task)
abbrev Input := { x : Candidate // T.valid x }
abbrev Query := T.Input × Candidate
abbrev Feasible := { q : T.Query // T.feasible q.1.val q.2 = true }

def enc (x : T.Input) := binary x.val
def pair (q : T.Query) := pairBits (T.enc q.1) (binary q.2)
def instanceAt (x : T.Input) (seed : Candidate) : Threshold.Instance Candidate :=
  ⟨T.feasible x.val,T.value x.val,T.maximize,seed⟩

theorem enc_inj : Function.Injective T.enc := fun _ _ h => Subtype.ext (binary_inj h)
theorem pair_inj : Function.Injective T.pair := by
  intro x y h
  have a := pairBits_inj h
  exact Prod.ext (T.enc_inj a.1) (binary_inj a.2)

structure Verifier where
  bound : Polynomial ℕ
  short : ∀ (x : T.Input) y, T.feasible x.val y = true → y.length ≤ bound.eval x.val.length
  test : Poly T.pair Computability.encodeBool (fun q => T.feasible q.1.val q.2)
  score : Poly (fun q : T.Feasible => T.pair q.val) Computability.encodeNat
    (fun q => T.value q.val.1.val q.val.2)

structure Approximation extends T.Verifier where
  B : ℕ
  pos : 0 < B
  seed : T.Input → Candidate
  time : Poly T.enc binary seed
  good : ∀ x, (T.instanceAt x (seed x)).ratio B 1 (seed x)

end Task

end CubicHP.Machine
