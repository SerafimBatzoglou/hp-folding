module

public import CubicHP.StackAdjacency

/-! Random access to the exact three-bit walk parser, including malformed and incomplete steps. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Walks

open BinarySource Clause Direction

def digit (y : Candidate) (i : ℕ) := y[i]?.getD 0
def stepAt (y : Candidate) (i : ℕ) : Option Site :=
  axis (digit y (3*i)) (digit y (3*i+1)) (digit y (3*i+2))

def steps (y : Candidate) (n : ℕ) :=
  List.ofFn (fun i : Fin n => (stepAt y i.val).getD 0)

def correct (y : Candidate) (n : ℕ) :=
  y.length = 3*n ∧ ∀ i : Fin n, (stepAt y i.val).isSome = true

instance (y : Candidate) (n : ℕ) : Decidable (correct y n) := by
  unfold correct
  infer_instance

theorem step_next (a b c : Bit) (y : Candidate) (i : ℕ) :
    stepAt (a::b::c::y) (i+1) = stepAt y i := by
  simp [stepAt,digit,Nat.mul_succ]

theorem next (a b c : Bit) (y : Candidate) (n : ℕ) :
    steps (a::b::c::y) (n+1) = (axis a b c).getD 0 :: steps y n := by
  unfold steps
  rw [List.ofFn_succ]
  simp only [Fin.val_succ,step_next]
  rfl

theorem check_next (a b c : Bit) (y : Candidate) (n : ℕ) :
    correct (a::b::c::y) (n+1) ↔ (axis a b c).isSome = true ∧ correct y n := by
  simp only [correct,List.length_cons,Nat.mul_succ,Fin.forall_fin_succ,Fin.val_succ,step_next]
  change y.length+1+1+1 = 3*n+3 ∧ (axis a b c).isSome = true ∧ _ ↔ _
  simp only [Nat.add_left_inj]
  tauto

theorem parse_iff (y : Candidate) (n : ℕ) (d : List Site) :
    parse y = some d ∧ d.length = n ↔ correct y n ∧ d = steps y n := by
  induction n generalizing y d with
  | zero =>
    constructor
    · rintro ⟨h,hd⟩
      have l := length_parse h
      simp [hd] at l
      subst y
      simp [correct,steps,List.length_eq_zero_iff.mp hd]
    · rintro ⟨h,rfl⟩
      have e : y = [] := List.length_eq_zero_iff.mp (by simpa using h.1)
      subst y
      simp [steps,parse]
  | succ n ih =>
    match y with
    | [] => simp [parse,correct,Nat.mul_succ]; grind
    | [_] | [_,_] => simp [parse,correct,Nat.mul_succ]
    | a::b::c::y =>
      rw [check_next,next]
      cases e : axis a b c with
      | none => simp [parse,e]
      | some t =>
        cases d with
        | nil => simp [parse,e]
        | cons z d =>
          have h : parse (a::b::c::y) = (parse y).map (t :: ·) := by
            cases p : parse y <;> simp [parse,e,p]
          rw [h]
          simp only [Option.map_eq_some_iff,List.cons.injEq,List.length_cons,Nat.succ.injEq,
            Option.isSome_some,true_and,Option.getD_some]
          specialize ih y d
          constructor
          · rintro ⟨⟨u,h,rfl,rfl⟩,len⟩
            obtain ⟨ok,eq⟩ := ih.mp ⟨h,len⟩
            exact ⟨ok,rfl,eq⟩
          · rintro ⟨ok,rfl,eq⟩
            obtain ⟨h,len⟩ := ih.mpr ⟨ok,eq⟩
            exact ⟨⟨d,h,rfl,rfl⟩,len⟩

end CubicHP.Machine.Stack.Walks
