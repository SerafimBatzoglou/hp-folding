module
public import TriAPX.Vertical

/-! Clear denominators in the vertical strip of Sections 7 and 9.
Allow ten extra spacings in the word-length estimate in order to
compare directly with nominal targets. -/
@[expose] public section
namespace TriAPX

structure FloorScale (E R M m T q : ℤ) : Prop where
  rows : 47 ≤ q
  spacing : E ≤ T
  radius : m = 10^6*(q+1)*T
  order : m ≤ M
  frame : 40000*M ≤ R

def floorAllowance (M T q : ℤ) := 2*M + (40+q)*T

/-- Equivalent for positive M to the registered height divided by M
lying strictly between -2-δ and δ, where δ=m/(10000 M). -/
def inBand (M m h : ℤ) := -20000*M-m < 10000*h ∧ 10000*h < m

namespace FloorScale
variable {E R M m T q : ℤ} (h : FloorScale E R M m T q) (e : 10 ≤ E)
include h e

theorem margin : 0 < m ∧ 0 ≤ floorAllowance M T q ∧
    5000*(floorAllowance M T q + 20*E) ≤ R ∧
    10000*(floorAllowance M T q - 2*M + 20*E) < m := by
  obtain ⟨a,b,c,d,f⟩ := h
  have t : 0 < T := by omega
  have k : 47*T ≤ q*T := mul_le_mul_of_nonneg_right a t.le
  unfold floorAllowance
  rw [mul_assoc,add_mul,one_mul] at c
  rw [add_mul]
  omega

theorem band {y : ℤ}
    (bound : -(floorAllowance M T q+20*E) ≤ y ∧ y < 5*E) : inBand M m y := by
  obtain ⟨_,_,_,b⟩ := h.margin e
  have n : 0 ≤ (40+q)*T := mul_nonneg (by have := h.rows; omega)
    (by have := h.spacing; omega)
  unfold floorAllowance at bound b
  unfold inBand
  omega

end FloorScale

theorem Placed.normalized {w : Word} {f : Fold w} {D : RoofData f} {C : Chord D.pair}
    {E R x y d M m T q : ℤ} {s : ℕ} (p : Placed D C E R x y)
    (scale : Scale E R d) (lower : D.pair.onReturn D.patch.2)
    (reg : D.cycle.Registered D.time E R) (tail : Tailed w s)
    (sizes : FloorScale E R M m T q) (cost : C.duration ≤ x-y+floorAllowance M T q) :
    (∀ j, C.hi < j → j < D.pair.a.2 → inBand M m (D.locate E R j).2) ∧
    ∀ B : ContactPair f, C.hi < B.a.1 → B.last < D.pair.a.2 →
      ∀ z ∈ B.circuit.disk, inBand M m (D.cycle.roofMap D.time E R z).2 := by
  obtain ⟨_,n,room,_⟩ := sizes.margin scale.minimum
  exact ⟨fun _ u v => sizes.band scale.minimum
    (p.insert_band scale lower reg tail n cost room u v),
    fun B u v _ h => sizes.band scale.minimum
      (p.disk_band scale lower reg tail n cost room B u v h)⟩

end TriAPX
