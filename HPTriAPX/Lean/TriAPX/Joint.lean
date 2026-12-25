module
public import TriAPX.Drift

/-! Couple the omissions to the width deficit before bounding either
loss. A smaller box has less room for missing sites. -/
@[expose] public section
namespace TriAPX
open Finset

theorem Scale.remainder {E R d S : ℤ} (s : Scale E R d)
    (l : 6*R-4*E < S) (h : S ≤ 6*R+E) : (S-6*R)^2 + 6*S + 12 ≤ 4*E*R := by
  have e := s.minimum
  have big : 1000*E ≤ R := by have := s.large; omega
  have a : (S-6*R)^2 ≤ (4*E)^2 := by
    linarith only [mul_nonneg (by omega : 0 ≤ S-6*R+4*E) (by omega : 0 ≤ 4*E-(S-6*R))]
  have b : 1000*E*E ≤ R*E := mul_le_mul_of_nonneg_right big (by omega)
  have c := mul_le_mul_of_nonneg_right e (by omega : 0 ≤ R)
  linarith only [a,b,c,h,big,e]

theorem Hex.Dense.joint {E R d : ℤ} {B : Hex} {X : Finset Site} (h : B.Dense X E R)
    (s : Scale E R d) :
    3*((B.sites \ X).card : ℤ) ≤ (3*(B.total-6*R)+4*E)*R := by
  have e := congrArg (fun n : ℕ => (n : ℤ)) (card_sdiff_add_card_eq_card h.cover)
  simp only [Int.natCast_add] at e
  have t := h.valid.identity
  unfold capacity at t
  linarith only [t,h.size,e,s.remainder (h.low s) h.span,
    sq_nonneg (B.u-B.v),sq_nonneg (B.v-B.w),sq_nonneg (B.w-B.u),sq_nonneg (B.cut₁-B.cut₂)]

theorem Scale.hundredth {E R d : ℤ} (s : Scale E R d) : Window R d 1 100 := by
  have := s.sizes
  exact ⟨by decide,by decide,by omega⟩

namespace Stops
variable {C : Circuit} {E R d : ℤ} (W : Stops C R d)

theorem central_price (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    (mass : 3*R^2-E*R ≤ (C.disk.card : ℤ)) {F : Subarcs} (h : Admissible F)
    (mid : W.Central 1 100 F) : W.projectedLoss F < 5*E := by
  have a := W.sharp_projection s per mass s.hundredth h mid
  have b := (C.dense per mass).joint s
  have := s.sizes
  have r : 0 < R := by omega
  have c := mul_le_mul_of_nonneg_right per r.le
  have u : C.box.total*R ≤ (C.len : ℤ)*R := mul_le_mul_of_nonneg_right (C.perimeter C.tight) r.le
  have e := mul_pos (by omega : 0 < E) r
  apply lt_of_mul_lt_mul_right _ r.le
  linarith only [a,b,c,u,e]

end Stops
end TriAPX
