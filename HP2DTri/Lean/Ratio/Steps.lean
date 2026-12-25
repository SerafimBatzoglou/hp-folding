module
public import Ratio.Boundary

/-! Word statistics computed on the literal list. -/
@[expose] public section
namespace Ratio
open Letter Finset

abbrev Test := Letter → Letter → Bool

def steps (p : Test) (w : Word) : Finset ℕ :=
  (range w.length).filter fun i =>
    if h : i+1 < w.length then p w[i] w[i+1] else false

def cross : Test := fun a b => decide (a ≠ b)
def joined : Test := fun a b => decide (a = H ∧ b = H)

theorem mem_steps {w : Word} {p : Test} {i : ℕ} : i ∈ steps p w ↔
    ∃ h : i+1 < w.length, p w[i] w[i+1] = true := by
  simp only [steps, mem_filter, mem_range]
  by_cases a : i+1 < w.length
  · simp [a, show i < w.length by omega]
  · simp [a]

theorem steps_nil (p : Test) : steps p [] = ∅ := by simp [steps]

theorem steps_one (p : Test) (a : Letter) : steps p [a] = ∅ := by
  ext i
  simp [mem_steps]

theorem steps_cons (p : Test) (a b : Letter) (w : Word) :
    steps p (a::b::w) =
      if p a b then insert 0 ((steps p (b::w)).image Nat.succ)
      else (steps p (b::w)).image Nat.succ := by
  ext i
  cases i with
  | zero => cases h : p a b <;> simp [mem_steps,h]
  | succ i =>
    have e : i.succ ∈ (steps p (b::w)).image Nat.succ ↔ i ∈ steps p (b::w) := by simp
    split <;> simp only [mem_insert, Nat.succ_ne_zero, false_or, e, mem_steps,
        List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ]

theorem steps_card (p : Test) (a b : Letter) (w : Word) :
    (steps p (a::b::w)).card = (steps p (b::w)).card + (if p a b then 1 else 0) := by
  rw [steps_cons]
  split <;> simp [card_image_of_injective _ Nat.succ_injective]

theorem centers_step (A : Finset ℕ) :
    centers (A.image Nat.succ) = (centers A).image Nat.succ := by
  ext i
  cases i <;> simp [centers]

theorem centers_insert (A : Finset ℕ) :
    (centers (insert 0 (A.image Nat.succ))).card =
      (centers A).card + (if 0 ∈ A then 1 else 0) := by
  have e : centers (insert 0 (A.image Nat.succ)) =
      if 0 ∈ A then insert 0 ((centers A).image Nat.succ) else (centers A).image Nat.succ := by
    ext i
    split <;> cases i <;> simp_all [centers]
  rw [e]
  split <;> simp [card_image_of_injective _ Nat.succ_injective]

theorem centers_card (p : Test) (a b : Letter) (w : Word) :
    (centers (steps p (a::b::w))).card = (centers (steps p (b::w))).card +
      (if p a b ∧ 0 ∈ steps p (b::w) then 1 else 0) := by
  rw [steps_cons]
  split
  · rw [centers_insert]
    simp_all
  · rw [centers_step, card_image_of_injective _ Nat.succ_injective]
    simp_all

theorem bonds_card (w : Word) : (bonds w).card = (steps joined w).card := by
  refine card_bij (fun ij _ => ij.1.val) ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    have hh : (w.get i = H ∧ w.get j = H) ∧ i.val + 1 = j.val := by
      simpa [bonds] using h
    refine mem_steps.mpr ⟨by dsimp; omega, ?_⟩
    simp only [joined, decide_eq_true_eq]
    exact ⟨hh.1.1,by simp only [hh.2]; exact hh.1.2⟩
  · rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl e
    have a : i.val + 1 = j.val := (mem_filter.mp hij).2
    have b : k.val + 1 = l.val := (mem_filter.mp hkl).2
    change i.val = k.val at e
    exact Prod.ext (Fin.ext e) (Fin.ext (by dsimp; omega))
  · intro i h
    obtain ⟨a,e⟩ := mem_steps.mp h
    simp only [joined,decide_eq_true_eq] at e
    refine ⟨(⟨i,by omega⟩,⟨i+1,a⟩),?_,rfl⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_hs.mpr e.1,mem_hs.mpr e.2⟩,rfl⟩

theorem hs_count (w : Word) : (hs w).card = w.count H := by
  rw [hs, ← List.count_ofFn]
  simp

end Ratio
