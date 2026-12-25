module

public import SquareFold.ReplayEvents

/-! Interpret the scheduler's signed labels directly on a grouped
arm. In particular the unsigned size of a label is the unit mass. -/
@[expose] public section
namespace SquareFold.Replay
open SquareFold.Units
variable {s t : Finset ℤ} {x : ℤ}

def signed (s t : Finset ℤ) (x d : ℤ) : ℤ := if x ∈ marks s t then -d else d

theorem concrete (h : x ∈ heads s) (t : Finset ℤ) :
    label (Tag.code s t x) =
      signed s t x (if x-2 ∈ s then 2 else 4) ::
        (if x ∈ pairs s then [signed s t (x+2) 2] else []) := by
  by_cases p : x ∈ pairs s
  · by_cases a : x ∈ marks s t <;> by_cases b : x+2 ∈ marks s t <;>
      by_cases e : x-2 ∈ s <;> simp only [Tag.code,signed,a,b,e,p,↓reduceIte] <;> rfl
  have no : x-2 ∉ s := fun e => (Finset.mem_filter.mp h).2 ((criterion _ _).mpr
    ⟨e,by rw [show x-2+2=x by omega]; exact ⟨head_mem h,p⟩⟩)
  by_cases a : x ∈ marks s t <;> simp only [Tag.code,signed,a,no,p,↓reduceIte] <;> rfl

theorem length_label (h : x ∈ heads s) (t : Finset ℤ) :
    (label (Tag.code s t x)).length = mass s x := by
  rw [concrete h,mass,List.length_cons]
  split <;> rfl

theorem price_label {y : ℤ} (hx : x ∈ heads s) (hy : y ∈ heads t) :
    price (Tag.code s t x) (Tag.code t s y) = ((2 + mass s x * mass t y : ℕ) : ℤ) := by
  rw [price,length_label hx,length_label hy,Nat.cast_add]
  rfl

theorem weak_length {a b : Gaps} (h : weak a b = true) : a.length = b.length := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [weak]
  | cons x xs ih =>
    cases b with
    | nil => simp [weak] at h
    | cons y ys =>
      rw [List.length_cons,List.length_cons,ih (Bool.and_eq_true_iff.mp h).2]

end SquareFold.Replay
