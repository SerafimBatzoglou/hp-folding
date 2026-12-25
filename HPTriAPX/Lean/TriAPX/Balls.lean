module
public import TriAPX.Disk

/-! Axial metric and quantitative size estimates for the actual
lattice disk of a simple cycle. -/
@[expose] public section
namespace TriAPX
open Finset

def gauge (z : Site) : ℤ := max |z.1| (max |z.2| |z.1-z.2|)

theorem gauge_le {z : Site} {r : ℤ} :
    gauge z ≤ r ↔
    (-r ≤ z.1 ∧ z.1 ≤ r) ∧ (-r ≤ z.2 ∧ z.2 ≤ r) ∧
    (-r ≤ z.1-z.2 ∧ z.1-z.2 ≤ r) := by
  simp only [gauge,max_le_iff,abs_le]

theorem gauge_nonneg (z : Site) : 0 ≤ gauge z :=
  (abs_nonneg _).trans (le_max_left ..)

theorem gauge_flip (x y : Site) : gauge (x-y) = gauge (y-x) := by
  apply le_antisymm
  · have := gauge_le.mp (le_refl (gauge (y-x)))
    simp only [gauge_le,Prod.fst_sub,Prod.snd_sub] at this ⊢
    omega
  have := gauge_le.mp (le_refl (gauge (x-y)))
  simp only [gauge_le,Prod.fst_sub,Prod.snd_sub] at this ⊢
  omega

theorem gauge_add (x y : Site) : gauge (x+y) ≤ gauge x + gauge y := by
  have := gauge_le.mp (le_refl (gauge x))
  have := gauge_le.mp (le_refl (gauge y))
  simp only [gauge_le,Prod.fst_add,Prod.snd_add]
  omega

theorem gauge_triangle (x y z : Site) : gauge (x-z) ≤ gauge (x-y) + gauge (y-z) := by
  simpa only [sub_add_sub_cancel] using gauge_add (x-y) (y-z)

def ball (o : Site) (r : ℤ) : Finset Site :=
  (Hex.mk (o.1-r) (o.1+r) (o.2-r) (o.2+r) (o.1-o.2-r) (o.1-o.2+r)).sites

theorem mem_ball {o x : Site} {r : ℤ} :
    x ∈ ball o r ↔ gauge (x-o) ≤ r := by
  simp only [ball,Hex.mem,axialBox,gauge_le,Prod.fst_sub,Prod.snd_sub]
  omega

theorem ball_card (o : Site) {r : ℤ} (hr : 0 ≤ r) :
    ((ball o r).card : ℤ) = 3*r^2+3*r+1 := by
  let B := Hex.mk (o.1-r) (o.1+r) (o.2-r) (o.2+r) (o.1-o.2-r) (o.1-o.2+r)
  have t : B.Valid := by
    constructor <;> simp only [B,Hex.cut₁,Hex.cut₂,Hex.u,Hex.v,Hex.w] <;> omega
  have a := t.area
  change (B.sites.card : ℤ) = _
  have h₁ : B.u = 2*r := by simp only [B,Hex.u]; omega
  have h₂ : B.v = 2*r := by simp only [B,Hex.v]; omega
  have h₃ : B.cut₁ = r := by simp only [B,Hex.cut₁]; omega
  have h₄ : B.cut₂ = r := by simp only [B,Hex.cut₂]; omega
  rw [h₁,h₂,h₃,h₄] at a
  linarith only [a]

namespace Hex

def center (B : Hex) (R : ℤ) : Site := (B.a+R,B.c+R)

variable {B : Hex} {E R d : ℤ} {X : Finset Site}

theorem Balanced.sandwich (bal : B.Balanced R d) :
    ball (B.center R) (R-16*d) ⊆ B.sites ∧ B.sites ⊆ ball (B.center R) (R+16*d) := by
  rcases bal with ⟨x,y,z,p,q⟩
  simp only [near,u,v,w,cut₁,cut₂] at x y z p q
  constructor <;> intro a ha <;>
    simp only [mem,axialBox,mem_ball,gauge_le,center,Prod.fst_sub,Prod.snd_sub] at ha ⊢ <;>
    omega

theorem Dense.balls (h : B.Dense X E R) (s : Scale E R d) :
    X ⊆ ball (B.center R) (R+16*d) ∧
    ((ball (B.center R) (R-16*d) \ X).card : ℤ) ≤ 4*d^2 := by
  obtain ⟨small,big⟩ := (h.balanced s).sandwich
  refine ⟨h.cover.trans big,?_⟩
  have sub : ball (B.center R) (R-16*d) \ X ⊆ B.sites \ X :=
    fun _ hx => mem_sdiff.mpr ⟨small (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  apply (Int.ofNat_le.mpr (card_le_card sub)).trans
  linarith only [h.missing s,s.upper]

end Hex

namespace Circuit
variable {E R d : ℤ} (C : Circuit)

noncomputable def center (R : ℤ) := C.box.center R

theorem stability (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    (mass : 3*R^2-E*R ≤ (C.disk.card : ℤ)) :
    6*R-4*E < C.box.total ∧ C.box.total ≤ C.len ∧
    C.box.Balanced R d ∧ ((C.box.sites \ C.disk).card : ℤ) ≤ 4*E*R ∧
    C.disk ⊆ ball (C.center R) (R+16*d) ∧
    ((ball (C.center R) (R-16*d) \ C.disk).card : ℤ) ≤ 4*d^2 := by
  have h := C.dense per mass
  exact ⟨h.low s,C.perimeter C.tight,h.balanced s,h.missing s,h.balls s⟩

end Circuit
end TriAPX
