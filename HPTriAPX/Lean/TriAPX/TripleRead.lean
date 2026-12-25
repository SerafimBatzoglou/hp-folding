module
public import TriAPX.ReadTime

/-! Characterize the recursive direction parser by independent tests
on indexed triples. The two unused triples and short suffixes fail. -/
@[expose] public section
namespace TriAPX.Binary
open CubicHP.BinarySource CubicHP.Machine CubicHP.Machine.Stack Program Finset

def loadBit (x : Candidate) (i : ℕ) := x[i]?.getD 0
def blockAt (x : Candidate) (i : ℕ) :=
  axis (loadBit x (3*i)) (loadBit x (3*i+1)) (loadBit x (3*i+2))

theorem shiftBlock (a b c : CubicHP.Clause.Bit) (x : Candidate) (i : ℕ) :
    blockAt (a::b::c::x) (i+1) = blockAt x i := by
  rw [blockAt,Nat.mul_succ]
  rfl

theorem parseRows (x : Candidate) {n : ℕ} (v : Fin n → Site) :
    parse x = some (List.ofFn v) ↔
      x.length = 3*n ∧ ∀ j, blockAt x j.val = some (v j) := by
  induction n generalizing x with
  | zero =>
    simp only [List.ofFn_zero,Fin.forall_fin_zero,and_true,mul_zero]
    constructor
    · intro h
      simpa using length_parse h
    intro h
    rw [List.length_eq_zero_iff.mp h]
    rfl
  | succ n ih =>
    match x with
    | [] => simp [parse,List.ofFn_succ]
    | [_] | [_,_] =>
      simp [parse,List.ofFn_succ]
      omega
    | a::b::c::x =>
      rw [List.ofFn_succ,parse,Fin.forall_fin_succ]
      simp only [Fin.val_zero,Fin.val_succ,shiftBlock,List.length_cons,Nat.mul_succ]
      change _ ↔ _ ∧ axis a b c = some (v 0) ∧ _
      have t := ih x (fun i => v i.succ)
      cases e : axis a b c <;> cases q : parse x <;>
        simp [q] at t ⊢ <;> grind

def stepAt (x : Candidate) (i : ℕ) := (blockAt x i).getD 0
def steps (x : Candidate) (n : ℕ) := List.ofFn (fun i : Fin n => stepAt x i.val)
def filled (x : Candidate) (n : ℕ) :=
  x.length = 3*n ∧ ∀ i : Fin n, (blockAt x i.val).isSome = true

theorem filled_parse {x : Candidate} {n : ℕ} (h : filled x n) :
    parse x = some (steps x n) := by
  apply (parseRows _ _).mpr
  refine ⟨h.1,fun j => ?_⟩
  have := h.2 j
  simp only [stepAt]
  cases e : blockAt x j.val <;> simp_all

theorem parse_filled {x : Candidate} {d : List Site} (h : parse x = some d) :
    filled x d.length := by
  have t := (parseRows x d.get).mp (by rw [List.ofFn_get]; exact h)
  exact ⟨t.1,fun j => by rw [t.2 j]; rfl⟩

end TriAPX.Binary
