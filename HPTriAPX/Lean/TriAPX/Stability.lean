module
public import TriAPX.Scale

/-! Nearly maximal area inside a bounding hexagon forces all six
axial bounds to lie near a common ideal hexagon. -/
@[expose] public section
namespace TriAPX
open Finset

def near (x y t : ℤ) := y-t ≤ x ∧ x ≤ y+t

theorem near_of_sq {x y t : ℤ} (ht : 0 ≤ t) (h : (x-y)^2 ≤ t^2) :
    near x y t := by
  unfold near
  rcases le_total x y with e|e
  · have v : (y-x)^2 ≤ t^2 := by linarith only [h]
    have := (sq_le_sq₀ (by omega) ht).mp v
    omega
  have := (sq_le_sq₀ (by omega) ht).mp h
  omega

namespace Hex
variable {B : Hex} {X : Finset Site} {E R d : ℤ}

structure Dense (B : Hex) (X : Finset Site) (E R : ℤ) : Prop where
  valid : B.Valid
  cover : X ⊆ B.sites
  size : 3*R^2-E*R ≤ (X.card : ℤ)
  span : B.total ≤ 6*R+E

theorem Valid.nonneg (t : B.Valid) : 0 ≤ B.total :=
  add_nonneg (add_nonneg t.horizontal t.vertical) t.diagonal

theorem Dense.low (h : B.Dense X E R) (s : Scale E R d) :
    6*R-4*E < B.total := by
  by_contra bad
  have a := capacity_mono h.valid.nonneg (le_of_not_gt bad)
  have m : (X.card : ℤ) ≤ B.sites.card := Int.ofNat_le.mpr (card_le_card h.cover)
  linarith only [a,s.estimates.2,h.valid.identity,h.size,m,
    sq_nonneg (B.u-B.v),sq_nonneg (B.v-B.w),sq_nonneg (B.w-B.u),
    sq_nonneg (B.cut₁-B.cut₂)]

theorem Dense.defect (h : B.Dense X E R) (s : Scale E R d) :
    12 * ((B.sites \ X).card : ℤ) +
    2*((B.u-B.v)^2 + (B.v-B.w)^2 + (B.w-B.u)^2) +
    3*(B.cut₁-B.cut₂)^2 ≤ 48*E*R := by
  have e := congrArg (fun n : ℕ => (n : ℤ)) (card_sdiff_add_card_eq_card h.cover)
  simp only [Int.natCast_add] at e
  have a := capacity_mono h.valid.nonneg h.span
  linarith only [a,s.estimates.1,h.valid.identity,h.size,e]

theorem Dense.missing (h : B.Dense X E R) (s : Scale E R d) :
    ((B.sites \ X).card : ℤ) ≤ 4*E*R := by
  linarith only [h.defect s,sq_nonneg (B.u-B.v),sq_nonneg (B.v-B.w),
    sq_nonneg (B.w-B.u),sq_nonneg (B.cut₁-B.cut₂)]

theorem close_width {u v w : ℤ} (s : Scale E R d)
    (lo : 6*R-4*E < u+v+w) (hi : u+v+w ≤ 6*R+E)
    (bd : 2*((u-v)^2+(v-w)^2+(w-u)^2) ≤ 48*E*R) : near u (2*R) (5*d) := by
  obtain ⟨_,le,_⟩ := s.sizes
  have d0 := s.positive
  have t : near (3*u) (u+v+w) (7*d) := by
    apply near_of_sq (by omega)
    linarith only [bd,s.upper,sq_nonneg (v-w),sq_nonneg d]
  unfold near at t ⊢
  omega

structure Balanced (B : Hex) (R d : ℤ) : Prop where
  x : near B.u (2*R) (5*d)
  y : near B.v (2*R) (5*d)
  z : near B.w (2*R) (5*d)
  first : near B.cut₁ R (10*d)
  last : near B.cut₂ R (10*d)

theorem Dense.balanced (h : B.Dense X E R) (s : Scale E R d) :
    B.Balanced R d := by
  have nonneg : (0:ℤ) ≤ (B.sites \ X).card := by omega
  have d0 := s.positive
  have q : near B.cut₁ B.cut₂ (4*d) := by
    apply near_of_sq (by omega)
    linarith only [h.defect s,s.upper,nonneg,sq_nonneg (B.u-B.v),
      sq_nonneg (B.v-B.w),sq_nonneg (B.w-B.u)]
  have lo := h.low s
  have hi := h.span
  unfold total at lo hi
  have bd : 2*((B.u-B.v)^2+(B.v-B.w)^2+(B.w-B.u)^2) ≤ 48*E*R := by
    linarith only [h.defect s,nonneg,sq_nonneg (B.cut₁-B.cut₂)]
  have x := close_width s lo hi bd
  have y := close_width (u := B.v) (v := B.w) (w := B.u) s (by omega) (by omega)
    (by linarith only [bd])
  have z := close_width (u := B.w) (v := B.u) (w := B.v) s (by omega) (by omega)
    (by linarith only [bd])
  have := B.widths
  unfold near at x y z q
  exact ⟨x,y,z,by unfold near; omega,by unfold near; omega⟩

end Hex
end TriAPX
