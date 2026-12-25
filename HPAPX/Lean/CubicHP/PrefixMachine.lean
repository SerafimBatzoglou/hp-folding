module

public import CubicHP.SourcePair

/-! Simulate at each possible length. The value comparison is used only after the feasibility test succeeds. -/
@[expose] public section
namespace CubicHP.Machine.Hardware

open NPComplete.CookLevin BinarySource Sim Wires Clause
variable {T : Task} {n : ℕ} (H : Hardware T) (x : T.Input)

def span (n : ℕ) := 2*x.val.length+1+n
def testTime (n : ℕ) := H.test.time.eval (span x n)
def scoreTime (n : ℕ) := H.score.time.eval (span x n)
def width (n : ℕ) := span x n + H.scoreTime x n
def start (n : ℕ) : Fin (bits n) := ⟨0,BinarySource.pos _⟩

def valid (j : Fin (n+1)) :=
  H.first.yes (start n) (tape (T.enc x) j) (H.testTime x n)

def output (j : Fin (n+1)) :=
  H.second.outputBit (start n) (tape (T.enc x) j) (H.scoreTime x n) (H.width x n)

theorem accepts (j : Fin (n+1)) (z : Assignment (bits n)) :
    (H.valid x j).run z = T.feasible x.val (shorter z j) := by
  apply H.first.boolean
  rw [on_tape]
  exact allow (M := H.test.toTM0ComputableAux) (H.test.outputsFun (x,shorter z j))
    (eval_mono_nat H.test.time (fits x z j))

theorem values (j : Fin (n+1)) (z : Assignment (bits n)) (good : T.feasible x.val (shorter z j) = true) :
    let bs := Computability.encodeNat (T.value x.val (shorter z j))
    bs.length ≤ H.width x n ∧ ∀ i < H.width x n, (H.output x j i).run z = digit bs i := by
  have h := allow (M := H.score.toTM0ComputableAux) (H.score.outputsFun ⟨(x,shorter z j),good⟩)
    (eval_mono_nat H.score.time (fits x z j))
  constructor
  · exact (machineOutputs_output_length h).trans (Nat.add_le_add_right (fits x z j) _)
  · intro i hi
    apply H.second.bit_at _ _ hi
    rw [on_tape]
    exact h

def branch (num den a : ℕ) (j : Fin (n+1)) :=
  Device.join (· && ·) (H.valid x j) (Device.test (start n) T.maximize num den a
    (H.width x n) (H.output x j))

theorem branch_iff {num den : ℕ} (np : 0 < num) (dp : 0 < den)
    (a : ℕ) (j : Fin (n+1)) (z : Assignment (bits n)) :
    (H.branch x num den a j).run z = true ↔ T.feasible x.val (shorter z j) = true ∧
      Wires.threshold T.maximize num den a (T.value x.val (shorter z j)) := by
  simp only [branch,Device.join,H.accepts,Bool.and_eq_true]
  exact and_congr_right fun ok => Device.test_iff _ _ np dp _ _ _ _ _
    (H.values x j z ok).1 (H.values x j z ok).2

end CubicHP.Machine.Hardware
