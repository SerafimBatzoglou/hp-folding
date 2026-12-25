module
public import TriAPX.Advance

/-! One global rounding of the variable centers. A successful
clause row needs observations only at its three columns, its 46
private advancing columns and the relevant auxiliary passages. -/
@[expose] public section
namespace TriAPX

structure Literal (v : ℕ) where
  index : Fin v
  positive : Bool

structure Clause (v : ℕ) where
  first : Literal v
  second : Literal v
  third : Literal v

abbrev VarData (v : ℕ) := Fin v → Option (Site × ℤ)
abbrev Assignment (v : ℕ) := Fin v → Bool
variable {v : ℕ} {M m : ℤ} {R : Transit M m}

def rounding (M : ℤ) (data : VarData v) : Assignment v := fun i =>
  match data i with
  | none => false
  | some (o,s) => readBit o M s

def Literal.trueAt (l : Literal v) (a : Assignment v) := a l.index = l.positive

def Clause.trueAt (C : Clause v) (a : Assignment v) :=
  C.first.trueAt a ∨ C.second.trueAt a ∨ C.third.trueAt a

instance (C : Clause v) (a : Assignment v) : Decidable (C.trueAt a) := by
  unfold Clause.trueAt Literal.trueAt
  infer_instance

def Trial.represents (T : Trial R) (l : Literal v) (data : VarData v) (p : ℤ) :=
  data l.index = some (T.o,T.s) ∧ T.schedule (literalTime M p l.positive)

theorem Trial.miss {T : Trial R} {l : Literal v} {data : VarData v} {p : ℤ}
    (h : T.represents l data p) (bad : ¬l.trueAt (rounding M data))
    (entry : p-8000*M ≤ R.delay T.entry) : p+8000*M < R.delay T.exit := by
  apply T.literal h.2 _ entry
  unfold Literal.trueAt rounding at bad
  rw [h.1] at bad
  exact bad

structure ClauseRow (M m : ℤ) (data : VarData v) (C : Clause v) where
  row : Transit M m
  A : Trial row
  B : Trial row
  Z : Trial row
  lead : A.lead
  first : A.represents C.first data 0
  second : B.represents C.second data (200000*M)
  third : Z.represents C.third data (400000*M)
  ab : Bridge A B 0
  bz : Bridge B Z (200000*M)

theorem ClauseRow.satisfied {data : VarData v} {C : Clause v} (H : ClauseRow M m data C) :
    C.trueAt (rounding M data) := by
  have size := H.row.scale
  by_contra no
  obtain ⟨a,b,c⟩ := not_or.mp no |>.imp_right not_or.mp
  have start := H.A.initial H.lead H.first.2
  have x := Trial.miss H.first a (by omega)
  have y := H.ab.cross x H.second.2
  have z := Trial.miss H.second b (by omega)
  have t := H.bz.cross z H.third.2
  have u := Trial.miss H.third c (by omega)
  have limit : H.row.delay H.row.b ≤ 400001*M := H.row.limit
  have := (H.row.ends H.Z.atExit).2
  omega

end TriAPX
