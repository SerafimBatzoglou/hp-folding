module

public import HP3D.CompactSlotCRev
public import HP3D.WideTransfer

/-! Translate graph charges and affine margins to the two groups of polynomial variables. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Vector
open HP3D.Wide

open HP3D.Wide.Tensor (Form)

def project (f : ℕ → Form) (i : ℕ) : Matrix → Form
  | [] => fun _ => 0
  | (l,v)::xs => fun j => v i * f l j + project f i xs j

def rent (f : ℕ → Form) (costs grants : Matrix) (i : ℕ) : Form :=
  fun j => project f i costs j + project f i grants j

def labels (m : Matrix) := m.map Prod.fst

def positive (t : ℕ) (m : Matrix) := m.all fun a =>
  (List.range t).all fun i => decide (0 ≤ a.2 i)

variable {n m t : ℕ} {x y : ℕ → ℝ} {f g : ℕ → Form}

theorem projection (n : ℕ) (x : ℕ → ℝ) (f : ℕ → Form) (i : ℕ) (d : Matrix) :
    Tensor.value n x (project f i d) = amount (fun l => Tensor.value n x (f l)) i d := by
  induction d with
  | nil => simp [Tensor.value,project,amount]
  | cons a d ih =>
    obtain ⟨l,v⟩ := a
    rw [amount,← ih]
    simp only [Tensor.value,project,Int.cast_add,Int.cast_mul,mul_add,sum_add_distrib,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    ring

theorem combine (i : ℕ) (d : Matrix) :
    Tensor.value n x (project f i d) + Tensor.value m y (project g i d) =
      amount (fun l => Tensor.value n x (f l) + Tensor.value m y (g l)) i d := by
  rw [projection,projection]
  induction d with
  | nil => simp [amount]
  | cons a d ih =>
    obtain ⟨l,v⟩ := a
    rw [amount,amount,amount,mul_add,← ih]
    ring

theorem mapped {d : Matrix} {z : ℕ → ℝ} {s : ℝ} (i : ℕ)
    (h : ∀ l ∈ labels d, Tensor.value n x (f l) + Tensor.value m y (g l) = s*z l) :
    Tensor.value n x (project f i d) + Tensor.value m y (project g i d) = s*amount z i d := by
  rw [combine]
  induction d with
  | nil => simp [amount]
  | cons a d ih =>
    obtain ⟨l,v⟩ := a
    simp only [labels,List.map_cons,List.mem_cons] at h
    rw [amount,amount,h l (.inl rfl),ih (fun k e => h k (.inr e))]
    ring

theorem give {d : Matrix} (pos : positive t d)
    (h : ∀ l ∈ labels d, 0 ≤ Tensor.value n x (f l) + Tensor.value m y (g l)) {i : ℕ} (hi : i < t) :
    0 ≤ Tensor.value n x (project f i d) + Tensor.value m y (project g i d) := by
  rw [combine]
  unfold positive at pos
  induction d with
  | nil => exact le_rfl
  | cons a d ih =>
    obtain ⟨l,v⟩ := a
    simp only [labels,List.map_cons,List.mem_cons] at h
    rw [List.all_cons,Bool.and_eq_true] at pos
    have k : 0 ≤ v i := of_decide_eq_true (List.all_eq_true.mp pos.1 i (List.mem_range.mpr hi))
    exact add_nonneg (mul_nonneg (by exact_mod_cast k) (h l (.inl rfl)))
      (ih pos.2 (fun k e => h k (.inr e)))

theorem total {d e : Matrix} {z : ℕ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (good : ∀ i < t, 0 ≤ amount z i d)
    (graph : ∀ l ∈ labels d, Tensor.value n x (f l) + Tensor.value m y (g l) = s*z l)
    (pos : positive t e)
    (offers : ∀ l ∈ labels e, 0 ≤ Tensor.value n x (f l) + Tensor.value m y (g l)) :
    ∀ i < t, 0 ≤ Tensor.value n x (rent f d e i) + Tensor.value m y (rent g d e i) := by
  intro i hi
  have h := add_nonneg ((mapped i graph).symm ▸ mul_nonneg hs (good i hi) :
    0 ≤ Tensor.value n x (project f i d)+Tensor.value m y (project g i d)) (give pos offers hi)
  simp only [Tensor.value,rent,Int.cast_add,mul_add,sum_add_distrib] at h ⊢
  linarith only [h]

end Vector

end
end HP3D.Profile.Compact
