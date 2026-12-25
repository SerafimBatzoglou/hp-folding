module
public import TriAPX.Shift

/-! Transfer the exact integer roof window to the rescaled central
portion of one part. The backwards window uses the preceding part. -/
@[expose] public section
namespace TriAPX

def RoofTime (R t : ℤ) := |2*t-R| * 500 ≤ R

theorem RoofTime.central_part {E R d t τ p : ℤ} (h : RoofTime R t)
    (s : Scale E R d) (low : R - 240*d ≤ p)
    (high : p ≤ R + 1201*d) (shift : |τ| ≤ 85000*d) :
    0 ≤ τ+t ∧ τ+t ≤ p ∧ central 1 100 p (τ+t) ∧
    0 ≤ p+τ-t ∧ p+τ-t ≤ p ∧ central 1 100 p (p+τ-t) := by
  have := s.sizes
  simp only [RoofTime,central,abs_eq_max_neg] at shift h ⊢
  omega

theorem RoofTime.half {R : ℤ} (hr : 500 ≤ R) : RoofTime R (R/2) := by
  rw [RoofTime,abs_eq_max_neg]
  omega

namespace Stops
variable {C : Circuit} {E R d : ℤ} (W : Stops C R d)
  (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
include s per

theorem central_register (mass : 3*R^2-E*R ≤ (C.disk.card : ℤ))
    (i : Ray) {a b : ℤ} (na : 0 ≤ a) (nb : 0 ≤ b)
    (ca : central 1 100 (W.gap i) a) (cb : central 1 100 (W.gap i) b) :
    gauge (C.atTime ((W.time i : ℤ)+b) -
      (C.atTime ((W.time i : ℤ)+a) + scaleSite (b-a) (W.side i))) < 5*E := by
  have aux := W.register s per mass i (a := a.toNat) (b := b.toNat)
  simpa only [sample,Int.toNat_of_nonneg na,Int.toNat_of_nonneg nb] using
    aux (by rwa [Int.toNat_of_nonneg na]) (by rwa [Int.toNat_of_nonneg nb])

namespace Shift
variable {W} {q : ℕ} {i : Ray} {τ : ℤ} (h : W.Shift q i τ)
include h

theorem forward {t : ℤ} (w : RoofTime R t) :
    0 ≤ τ+t ∧ τ+t ≤ W.gap i ∧ central 1 100 (W.gap i) (τ+t) := by
  have := s.sizes
  have hi := W.upper (by omega) per i
  obtain ⟨l,r,c,_⟩ := w.central_part s (W.lower (by omega) i) (by omega) h.small
  exact ⟨l,r,c⟩

theorem backward {t : ℤ} (w : RoofTime R t) :
    0 ≤ W.gap (before i)+τ-t ∧ W.gap (before i)+τ-t ≤ W.gap (before i) ∧
      central 1 100 (W.gap (before i)) (W.gap (before i)+τ-t) := by
  have := s.sizes
  have hi := W.upper (by omega) per (before i)
  exact (w.central_part s (W.lower (by omega) (before i)) (by omega) h.small).2.2.2

theorem roof (mass : 3*R^2-E*R ≤ (C.disk.card : ℤ)) {a b : ℤ}
    (ha : RoofTime R a) (hb : RoofTime R b) :
    gauge (C.atTime ((q : ℤ)+b) -
      (C.atTime ((q : ℤ)+a) + scaleSite (b-a) (W.side i))) < 5*E := by
  obtain ⟨l,_,ca⟩ := h.forward s per ha
  obtain ⟨r,_,cb⟩ := h.forward s per hb
  have t := W.central_register s per mass i l r ca cb
  rw [h.align,h.align]
  rwa [add_sub_add_left_eq_sub] at t

theorem reverse_roof (mass : 3*R^2-E*R ≤ (C.disk.card : ℤ)) {a b : ℤ}
    (ha : RoofTime R a) (hb : RoofTime R b) :
    gauge (C.atTime ((q : ℤ)-b) -
      (C.atTime ((q : ℤ)-a) + scaleSite (a-b) (W.side (before i)))) < 5*E := by
  obtain ⟨l,_,ca⟩ := h.backward s per ha
  obtain ⟨r,_,cb⟩ := h.backward s per hb
  have t := W.central_register s per mass (before i) l r ca cb
  rw [h.reverse_align,h.reverse_align]
  rwa [sub_sub_sub_cancel_left] at t

end Shift
end Stops
end TriAPX
