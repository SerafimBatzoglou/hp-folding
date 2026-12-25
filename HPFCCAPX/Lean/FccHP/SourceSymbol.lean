module

public import FccHP.SourcePadding

/-! Read the padded candidate symbol, or the blank beyond its last delimiter, using only binary gates. -/
@[expose] public section
namespace FccHP.Source
open Turing TM0 NPComplete.CookLevin
open Format (Data)
variable {u a : Data} {m n t k : ℕ} {X Y : Type}

open Verifier Protect

def present (k i : ℕ) : Form (Fin (k+1)) :=
  Form.someOf (Equiv.refl _) fun j =>
    .bin (fun b _ => decide (i < j.val) && b) (.leaf j) (.leaf j)

theorem present_eq (w : Bits (k+1)) (i : ℕ) :
    (present k i).value w = true ↔ i < cutoff w := by
  simp only [present,Form.some_spec,Form.value,Bool.and_eq_true,decide_eq_true_eq,below]

theorem present_size (k i : ℕ) : (present k i).cost ≤ 1+(k+1)*(1+1) := by
  apply Form.some_size
  intro j
  exact le_rfl

def ask (k i : ℕ) (f : Symbol → Bool) : Form (Fin (k+1)) :=
  if h : i < k+1 then
    .bin (fun p q => f (if p then some q else none)) (present k i) (.leaf ⟨i,h⟩)
  else .lit (f none)

theorem ask_eq (w : Bits (k+1)) (i : ℕ) (f : Symbol → Bool) :
    (ask k i f).value w = f ((unpack w)[i]?) := by
  rw [ask,unpack_bit]
  split
  · simp only [Form.value,present_eq]
  rfl

theorem ask_size (k i : ℕ) (f : Symbol → Bool) : (ask k i f).cost ≤ 2*(k+1)+2 := by
  rw [ask]
  split <;> simp only [Form.cost] <;> have := present_size k i <;> omega

def loadAt (u : Data) (k : ℕ) (i : ℤ) (f : Symbol → Bool) : Form (Fin (k+1)) :=
  let l := pairBits u []
  if i < 0 then .lit (f none)
  else if i.toNat < l.length then .lit (f (l[i.toNat]?))
  else ask k (i.toNat-l.length) f

theorem loadAt_eq (w : Bits (k+1)) (u : Data) (i : ℤ) (f : Symbol → Bool) :
    (loadAt u k i f).value w =
      f (if i < 0 then none else (pairBits u (unpack w))[i.toNat]?) := by
  have e : pairBits u (unpack w) = pairBits u [] ++ unpack w := by simp [pairBits]
  rw [loadAt,e]
  by_cases h : i < 0
  · simp [h,Form.value]
  by_cases g : i.toNat < (pairBits u []).length
  · simp only [h,g,↓reduceIte,Form.value,List.getElem?_append_left g]
  simp only [h,g,↓reduceIte,ask_eq,List.getElem?_append_right (le_of_not_gt g)]

end FccHP.Source
