module

public import FccHP.TowerSplit

/-! Descent of irreducibility through a factorization over a larger field. -/
@[expose] public section
namespace FccHP.Tower
open QuadraticAlgebra
variable {K : Type} [Field K] {c : K}

open Polynomial
noncomputable section

variable {E : Type} [Field E]

theorem cancel {a b f g : E[X]} (ma : a.Monic) (hb : Irreducible b)
    (mf : f.Monic) (mg : g.Monic) (e : f*g = a*b) (d : a ∣ f) (ne : f ≠ a) :
    g = 1 := by
  obtain ⟨s,rfl⟩ := d
  rw [mul_assoc] at e
  rcases hb.isUnit_or_isUnit (mul_left_cancel₀ ma.ne_zero e).symm with u|u
  · have ms : s.Monic := by
      change (a*s).leadingCoeff = 1 at mf
      rwa [leadingCoeff_mul,ma.leadingCoeff,one_mul] at mf
    exact False.elim (ne (by rw [ms.eq_one_of_isUnit u,mul_one]))
  exact mg.eq_one_of_isUnit u

theorem descend (φ : K →+* E) {P : K[X]} {a b : E[X]} (mp : P.Monic) (nz : P ≠ 1)
    (ma : a.Monic) (ha : Irreducible a) (hb : Irreducible b) (eq : P.map φ = a*b)
    (out : ∀ f : K[X], f.map φ ≠ a) : Irreducible P := by
  apply (irreducible_of_monic mp nz).mpr
  intro f g mf mg e
  have h : f.map φ * g.map φ = a*b := by rw [← Polynomial.map_mul,e,eq]
  have d := ha.prime.dvd_or_dvd (show a ∣ f.map φ * g.map φ from h.symm ▸ dvd_mul_right a b)
  have inj := Polynomial.map_injective φ (RingHom.injective φ)
  rcases d with d|d
  · right
    apply inj
    rw [Polynomial.map_one]
    exact cancel ma hb (mf.map φ) (mg.map φ) h d (out _)
  left
  apply inj
  rw [Polynomial.map_one]
  exact cancel ma hb (mg.map φ) (mf.map φ) ((mul_comm _ _).trans h) d (out _)
end

end FccHP.Tower
