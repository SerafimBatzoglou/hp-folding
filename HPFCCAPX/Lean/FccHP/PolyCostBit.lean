module

public import FccHP.PolyCostPowers

/-! In the output layout block zero holds the port and the remaining blocks hold evaluations. All other bits are zero. -/
@[expose] public section
namespace FccHP.PolyCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding Tower
open FieldTable (Ops idOf Element)
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ} {L : ∀ s, Level (k s)}
variable {x y : ∀ s, (L s).F} {u v : ∀ s, List (L s).F}

def address {F : Type} (x : F) (f : ℕ → F) (i : ℕ) :=
  if i = 0 then x else f (i-1)

theorem choose {F : Type} (x : F) (f : ℕ → F) (j : Fin (K+1)) :
    Fin.cases x (fun i => f i.val) j = address x f j.val := by
  cases j using Fin.cases <;> simp [address]

theorem bit {F : Type} (number : Fin (2^B) ≃ F) (x : F) (f : ℕ → F) (K : ℕ) (j : Fin M) :
    (fieldBits number (x,fun i : Fin K => f i.val) j).toNat =
      if j.val < (K+1)*B then
        ((number.symm (address x f (j.val/B))).val.testBit (j.val%B)).toNat else 0 := by
  unfold fieldBits
  split
  · simp only [choose]
    rfl
  rfl

def formula (z : ℕ) (f : ℕ → ℕ) (b k j : ℕ) :=
  if j < (k+1)*b then ((address z f (j/b)).testBit (j%b)).toNat else 0

theorem bit_eq {F : Type} (number : Fin (2^B) ≃ F) (x : F) (f : ℕ → F) (K : ℕ) (j : Fin M) :
    formula (number.symm x).val (fun i => (number.symm (f i)).val) B K j.val =
      (fieldBits number (x,fun i : Fin K => f i.val) j).toNat := by
  rw [bit,formula,address,address]
  split_ifs <;> rfl

end FccHP.PolyCost
