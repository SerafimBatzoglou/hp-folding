module
public import TriAPX.StripeDue

/-! All prescribed test offsets are integral numbers of cells.
A legal phase leaves every cell strictly inside the test region. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions

def literalOffset (a : Fin 3) (sign : Bool) : ℤ :=
  200*(a.val : ℤ) + if sign then -25 else 25
def advanceOffset (a : Fin 2) (i : Fin 23) : ℤ :=
  200*(a.val : ℤ) + min 196 (max 104 (62+8*(i.val : ℤ)))

theorem literalRange (a : Fin 3) (sign : Bool) :
    -500 ≤ literalOffset a sign ∧ literalOffset a sign ≤ 500 := by
  unfold literalOffset
  split <;> omega

theorem advanceRange (a : Fin 2) (i : Fin 23) :
    -500 ≤ advanceOffset a i ∧ advanceOffset a i ≤ 500 := by
  unfold advanceOffset
  omega

theorem literalValue (M : ℤ) (a : Fin 3) (sign : Bool) :
    1000*literalOffset a sign*M = literalTime M (200000*(a.val : ℤ)*M) sign := by
  unfold literalOffset literalTime
  split <;> ring

theorem advanceValue {M : ℤ} (pos : 0 ≤ M) (a : Fin 2) (i : Fin 23) :
    1000*advanceOffset a i*M = 200000*(a.val : ℤ)*M + advanceTime M i.val := by
  unfold advanceOffset advanceTime advanceLo
  rw [mul_add,add_mul,mul_min_of_nonneg _ _ (by decide : (0 : ℤ) ≤ 1000),
      mul_max_of_nonneg _ _ (by decide : (0 : ℤ) ≤ 1000),
      min_mul_of_nonneg _ _ pos,max_mul_of_nonneg _ _ pos]
  rw [show 1000*(200*(a.val : ℤ))*M = 200000*(a.val : ℤ)*M by ring,
    show 1000*(62+8*(i.val : ℤ))*M = (8000+8000*(i.val : ℤ))*M+54000*M by ring]
  rfl

variable {P : Dimensions}
def cellIndex (i : Fin P.N) (d : ℤ) := 10000*((i.val : ℤ)+1)+d

theorem testRange (i : Fin P.N) {d p : ℤ} (range : -500 ≤ d ∧ d ≤ 500)
    (phase : 0 ≤ p ∧ p ≤ 4) :
    1 ≤ cellIndex i d - 100*p ∧ cellIndex i d - 100*p ≤ P.cells := by
  unfold cellIndex cells
  omega

theorem testOrder {i j : Fin P.N} (h : i < j) {d e : ℤ} (u : -500 ≤ d ∧ d ≤ 500)
    (v : -500 ≤ e ∧ e ≤ 500) (p : ℤ) :
    cellIndex i d - 100*p + 9000 ≤ cellIndex j e - 100*p := by
  unfold cellIndex
  omega

theorem testValue (i : Fin P.N) (d : ℤ) :
    100000*(cellIndex i d*P.step-P.column i) = 1000*d*P.M := by
  unfold cellIndex column
  rw [P.grid.1]
  ring

end TriAPX.Patch.Dimensions
