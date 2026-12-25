module

public import CubicHP.PortReduction

/-! An explicit fixed-width representation of arbitrary binary
    candidates of length at most n, including the empty string. -/
@[expose] public section
namespace CubicHP.BinarySource
open Clause Threshold

abbrev Candidate := List Bit
def bits (n : ℕ) := n + (n+1)
theorem pos (n : ℕ) : 0 < bits n := by unfold bits; omega

def extract (n : ℕ) (b : Assignment (bits n)) : Candidate :=
  let data := List.ofFn (fun i : Fin n => b (finSumFinEquiv (.inl i)))
  let len := Alphabet.symbol (s := n) (fun j => b (finSumFinEquiv (.inr j)))
  data.take len.val

variable {n : ℕ} (w : Candidate)
def pad (h : w.length ≤ n) : Assignment (bits n) :=
  fun p => (Sum.elim (fun i : Fin n => w[i.val]?.getD 0)
    (Alphabet.writeSymbol (s := n) ⟨w.length,Nat.lt_succ_of_le h⟩)) (finSumFinEquiv.symm p)

theorem roundtrip (h : w.length ≤ n) : extract n (pad w h) = w := by
  simp only [extract,pad,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,
    Alphabet.symbol_write]
  apply List.ext_getElem
  · simp [min_eq_left h]
  · intro i h₁ h₂
    simp [List.getElem?_eq_getElem h₂]

def Bounded (I : Instance Candidate) (n : ℕ) : Prop :=
  ∀ w, I.feasible w = true → w.length ≤ n

theorem represents (I : Instance Candidate) (bound : Bounded I n) (u v i : ℕ)
    (yes : ∃ x, I.test u v i x = true) :
    ∃ b, I.test u v i (extract n b) = true := by
  obtain ⟨x,ok⟩ := yes
  have low := bound x ((I.test_iff ..).mp ok).1
  exact ⟨pad x low,by rwa [roundtrip]⟩

end CubicHP.BinarySource
