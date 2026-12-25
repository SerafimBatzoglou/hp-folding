module

public import SquareFold.CountScan
public import SquareFold.PeeledArea

/-! Exact concentration after peeling, with both part counts fixed.
The ordinary bill bounds their product before the nested scan starts. -/
@[expose] public section
namespace SquareFold.Large.Parts
open Middle
variable {xs ys : List ℕ} {h c E F l r B C G : ℤ}

theorem sum_cap (x : Parts xs h) : (xs.sum:ℤ) ≤ xs.length*h := by
  induction xs with
  | nil => simp
  | cons i t ih =>
    have a := x.cap i (by simp)
    have b := ih ⟨fun j m => x.pos j (by simp [m]),fun j m => x.cap j (by simp [m])⟩
    simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    omega

theorem min_count (x : Parts xs h) (e : E ≤ (xs.sum:ℤ)) (hp : 2 ≤ h) (ep : 1 ≤ E) :
    1 ≤ (E+h-1)/h ∧ (E+h-1)/h ≤ (xs.length:ℤ) := by
  constructor
  · exact (Int.le_ediv_iff_mul_le (by omega)).mpr (by omega)
  exact (Int.ediv_le_iff_le_mul (by omega)).mpr (by have := x.sum_cap; omega)

theorem peel_minimum (x : Parts xs h) (y : Parts ys c)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ)) :
    (xs.length:ℤ)*ys.length + minimumPairs (E-xs.length) (F-ys.length) (h-1) (c-1)
      ≤ (runPairs xs ys:ℤ) := by
  have a := exact_min (E := (E-xs.length).toNat) (F := (F-ys.length).toNat)
    x.peeled_cap y.peeled_cap (by have := x.rest; omega) (by have := y.rest; omega)
  have b := (x.raising (le_max_left h c)).strip (y.raising (le_max_right h c))
  rw [← Nat.cast_mul]
  unfold minimumPairs
  omega

theorem count_accept (x : Parts xs h) (y : Parts ys c)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ))
    (ordinary : 2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) ≤ B)
    (posted : G + 2*(runPairs xs ys:ℤ) - xs.length*(ys.length:ℤ) ≤ B)
    (gap : (ys.length:ℤ) ≤ xs.length+l+r) (charge : C ≤ 8*G) :
    countFail B h c E F l r C = false := by
  apply Bool.eq_false_iff.mpr
  intro scan
  obtain ⟨bounds,all⟩ := Bool.and_eq_true_iff.mp scan
  obtain ⟨hp,cp,ep,fp⟩ := of_decide_eq_true bounds
  obtain ⟨p,lp⟩ := x.min_count e hp ep
  obtain ⟨u,lu⟩ := y.min_count f cp fp
  rw [mul_assoc] at ordinary
  have cap : (xs.length:ℤ)*ys.length ≤ B/2 - minimumPairs E F h c := by
    have := minimum_lower x y e f
    omega
  have i := between all lp ((Int.le_ediv_iff_mul_le (by omega)).mpr
    ((mul_le_mul_of_nonneg_left lu (by omega)).trans cap))
  have j := between i lu (le_min gap ((Int.le_ediv_iff_mul_le (by omega)).mpr
    (by rw [mul_comm]; exact cap)))
  have k := of_decide_eq_true j
  rw [mul_assoc 4] at k
  have := x.peel_minimum y e f
  omega

end SquareFold.Large.Parts
