module

public import CubicHP.WireCompare

/-! Boolean devices for each direction of the scaled objective test, including zero values. -/
@[expose] public section
namespace CubicHP.Wires

open Clause
def threshold (maximize : Bool) (num den a x : ℕ) : Prop :=
  if maximize then num*a ≤ den*x else num*x ≤ den*a

def limit (maximize : Bool) (num den a : ℕ) :=
  if maximize then (num*a-1)/den else (den*a)/num

def interpret (maximize : Bool) (num a : ℕ) (b : Bool) :=
  if maximize then decide (num*a = 0) || !b else b

theorem cutoff {num den : ℕ} (np : 0 < num) (dp : 0 < den) (a x : ℕ) (b m : Bool)
    (h : b = true ↔ x ≤ limit m num den a) :
    interpret m num a b = true ↔ threshold m num den a x := by
  cases m
  · simpa only [limit,threshold,interpret,Bool.false_eq_true,↓reduceIte,
      Nat.le_div_iff_mul_le np,Nat.mul_comm x num] using h
  · simp only [limit,↓reduceIte,Nat.le_div_iff_mul_le dp,Nat.mul_comm x den] at h
    simp only [interpret,threshold,↓reduceIte,Bool.or_eq_true,decide_eq_true_eq]
    rw [show (!b) = true ↔ ¬ b = true by cases b <;> decide,h]
    omega

namespace Device
variable {X : Type} (x : X)

def test (m : Bool) (num den a width : ℕ) (f : ℕ → Device X) :=
  join (fun t _ => interpret m num a t)
    (scan x width f (limit m num den a) (constant x true)) (constant x false)

theorem test_iff (m : Bool) {num den : ℕ} (np : 0 < num) (dp : 0 < den)
    (a w : ℕ) (f : ℕ → Device X) (z : X → Bit) (y : ℕ)
    (len : (Computability.encodeNat y).length ≤ w)
    (ok : ∀ i < w, (f i).run z = digit (Computability.encodeNat y) i) :
    (test x m num den a w f).run z = true ↔ threshold m num den a y := by
  unfold test
  apply cutoff np dp
  rw [scanned x _ _ _ _ _ _ len ok,value_nat,constant_run]
  simp only [and_true]
  omega

theorem test_cost (m : Bool) (num den a w : ℕ) (f : ℕ → Device X)
    (b : ℕ) (h : ∀ i < w, (f i).cost ≤ b) :
    (test x m num den a w f).cost ≤ 4 + w*(b+1) := by
  have le := scan_cost x w f (limit m num den a) (constant x true) b h
  change _ ≤ 1+1+w*(b+1) at le
  change 1+1+_ ≤ _
  omega
end Device

end CubicHP.Wires
