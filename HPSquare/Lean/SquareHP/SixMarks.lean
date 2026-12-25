module

public import SquareHP.Origin
import Mathlib.Tactic.Ring

/-! Sum an interval with six exceptional spacers and compute the four
    numbered lengths on a central row without discarding rounding terms. -/
@[expose] public section
namespace SquareHP.Rails

theorem sum_six {a b i j k l m n : ℕ} (f : ℕ → ℕ)
    (lo : a ≤ i) (p : i < j) (q : j < k) (r : k < l) (s : l < m) (t : m < n) (hi : n < b)
    (plain : ∀ x, a ≤ x → x < b → x ≠ i → x ≠ j → x ≠ k → x ≠ l → x ≠ m → x ≠ n →
      f x = 118) :
    ∑ x ∈ Finset.Ico a b, f x =
      f i + f j + f k + f l + f m + f n + 118*(b-a-6) := by
  let T : Finset ℕ := {i,j,k,l,m,n}
  have sub : T ⊆ Finset.Ico a b := by
    intro x h
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at h
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have rest (x) (h : x ∈ Finset.Ico a b \ T) : f x = 118 := by
    simp only [T,Finset.mem_sdiff,Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton] at h
    apply plain <;> omega
  have a₀ : i ∉ ({j,k,l,m,n} : Finset ℕ) := by simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have a₁ : j ∉ ({k,l,m,n} : Finset ℕ) := by simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have a₂ : k ∉ ({l,m,n} : Finset ℕ) := by simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have a₃ : l ∉ ({m,n} : Finset ℕ) := by simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have a₄ : m ∉ ({n} : Finset ℕ) := by simp only [Finset.mem_singleton]; omega
  rw [← Finset.sum_sdiff sub,Finset.sum_congr rfl rest,Finset.sum_const,smul_eq_mul,
    Finset.card_sdiff_of_subset sub,Nat.card_Ico]
  simp only [T,Finset.sum_insert a₀,Finset.sum_insert a₁,Finset.sum_insert a₂,Finset.sum_insert a₃,
    Finset.sum_insert a₄,Finset.sum_singleton,Finset.card_insert_of_notMem a₀,
    Finset.card_insert_of_notMem a₁,Finset.card_insert_of_notMem a₂,Finset.card_insert_of_notMem a₃,
    Finset.card_insert_of_notMem a₄,Finset.card_singleton]
  omega

namespace Size
variable (s : Size) {l j : ℕ}

theorem code_total (a : j ≤ s.countF l) :
    s.codeLength 2 j 0 + s.codeLength 2 j 1 + s.codeLength 2 j 2 + s.codeLength 2 j 3 =
      s.wNat := by
  have pos (u : ℕ) := (s.V_bounds a u).2.2
  have eq : s.V j 0 + s.V j 1 + s.V j 2 + s.V j 3 = s.scaleW := by
    simp [V,codeWidth,Code.width,signedCode,s.quarter]
    unfold scaleW
    ring
  have := pos 0
  have := pos 1
  have := pos 2
  have := pos 3
  simp only [codeLength,↓reduceIte,wNat]
  omega

end Size
end SquareHP.Rails
