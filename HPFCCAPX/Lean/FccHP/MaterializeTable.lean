module

public import FccHP.IteratePolynomial

/-! Tabulate all endpoints, truth tables, input names and readings before crossing a round boundary. -/
@[expose] public section
namespace FccHP.Materialize
open Iterate
variable {X A : Type} {n N : ℕ}

abbrev pairs := Number.symbol.prod Number.symbol

structure Saved (N : ℕ) where
  vars : ℕ
  tests : ℕ
  left : Vector (Fin vars) tests
  right : Vector (Fin vars) tests
  values : Vector (Vector Table.Bit pairs.size) tests
  address : Vector (Fin vars) N
  readings : Vector (Vector Table.Bit Number.symbol.size) N

def store (B : System N) : Saved N where
  vars := B.vars
  tests := B.tests
  left := Vector.ofFn B.src.graph.left
  right := Vector.ofFn B.src.graph.right
  values := Vector.ofFn (fun i => Vector.ofFn (B.src.graph.test i ∘ pairs.id.symm))
  address := Vector.ofFn B.src.atInput
  readings := Vector.ofFn (fun j => Vector.ofFn (B.src.read j ∘ Number.symbol.id.symm))

def load (B : Saved N) : System N where
  vars := B.vars
  tests := B.tests
  src := {
    graph := {
      left := B.left.get
      right := B.right.get
      test i := (B.values.get i).get ∘ pairs.id }
    atInput := B.address.get
    read j := (B.readings.get j).get ∘ Number.symbol.id }

theorem read_vector (f : Fin n → X) : (Vector.ofFn f).get = f := by
  funext i
  simp [Vector.get]
  rfl

theorem tabulate_eq (a : Number A) (f : A → X) : (f ∘ a.id.symm) ∘ a.id = f := by
  funext i
  simp

theorem freeze_eq (B : System N) : load (store B) = B := by
  simp only [load,store,read_vector,tabulate_eq]

def run (B : System N) (t : ℕ) : ℕ → Saved N
  | 0 => store B
  | k+1 => store ((load (run B t k)).step t)

theorem run_eq (B : System N) (t k : ℕ) : load (run B t k) = B.run t k := by
  induction k with
  | zero => exact freeze_eq B
  | succ k ih => rw [run,freeze_eq,ih,System.run]

def amplify (B : System N) (t : ℕ) := load (run B t (Nat.clog 2 B.tests))

theorem amplify_eq (B : System N) (t : ℕ) : amplify B t = B.amplified t := run_eq _ _ _

def entries (B : Saved N) := (2+pairs.size)*B.tests + (1+Number.symbol.size)*N

theorem entries_le (B : Saved N) (enough : N ≤ B.tests) :
    entries B ≤ 275*B.tests := by
  change (2+256)*B.tests + (1+16)*N ≤ 275*B.tests
  omega

theorem run_entries (B : System N) (h : 0 < N) (le : N ≤ B.tests) (k : ℕ) {t : ℕ}
    (pos : 0 < t) (hk : k ≤ Nat.clog 2 B.tests) :
    entries (run B t k) ≤ 275 * ((2*B.tests)^exponent t * B.size) := by
  obtain ⟨e,z⟩ := run_size h le pos k
  rw [← run_eq] at e z
  apply (entries_le _ e).trans
  apply Nat.mul_le_mul_left
  apply ((Nat.le_add_left _ _).trans z).trans
  apply Nat.mul_le_mul_right
  by_cases q : overhead t = 0
  · rw [q]
    cases k
    · simp only [pow_zero]
      exact Nat.one_le_pow _ _ (by omega)
    simp
  exact (Nat.pow_le_pow_right (by omega : 0 < overhead t) hk).trans
    (bound_growth _ _ (h.trans_le le))

end FccHP.Materialize
