module

public import CubicHP.PrefixMachine

/-! Select the first length flag and obtain the exact threshold predicate on every padded string. -/
@[expose] public section
namespace CubicHP.Machine.Hardware

open BinarySource Sim Wires Clause
variable {T : Task} {n : ℕ} (H : Hardware T) (x : T.Input)

def enabled (j : Fin (n+1)) : Device (Fin (bits n)) :=
  Device.last (.var (finSumFinEquiv (.inr j)))

def select (n num den a : ℕ) : Device (Fin (bits n)) :=
  let f := H.branch (n := n) x num den a
  Device.choose enabled f (f 0) (List.finRange (n+1))

theorem selected (num den a : ℕ) (z : Assignment (bits n)) :
    (H.select x n num den a).run z =
    (H.branch x num den a (Alphabet.symbol (s := n)
      (fun j => z (finSumFinEquiv (.inr j))))).run z := by
  unfold select
  rw [Device.choose_eval]
  unfold Alphabet.symbol
  have eq (j : Fin (n+1)) :
      (enabled j).run z = decide (z (finSumFinEquiv (.inr j)) = 1) := rfl
  simp only [eq]
  cases (List.finRange (n+1)).find? (fun j => decide (z (finSumFinEquiv (.inr j)) = 1)) <;> rfl

def circuit (seed : Candidate) (n u v i : ℕ) :=
  (H.select x n (u^i) (v^i) (T.value x.val seed)).build id

theorem exact (seed : Candidate) {u v : ℕ} (pu : 0 < u) (pv : 0 < v)
    (i : ℕ) (z : Assignment (bits n)) :
    (H.circuit x seed n u v i).run z =
      (T.instanceAt x seed).test u v i (extract n z) := by
  unfold circuit
  rw [(Device.spec _ _ z).1,Function.comp_id,H.selected]
  apply Bool.eq_iff_iff.mpr
  rw [H.branch_iff x (Nat.pow_pos pu) (Nat.pow_pos pv),Threshold.Instance.test_iff]
  rfl

end CubicHP.Machine.Hardware
