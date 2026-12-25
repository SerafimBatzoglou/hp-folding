module
public import TriAPX.Brackets

/-! Equation (3.1) at rational width A/Q with integer endpoint times.
The proof actually gives the stronger coefficient 6 in place of 8. -/
@[expose] public section
namespace TriAPX
open Finset

namespace Stops

variable {C : Circuit} {E R d A Q : ℤ} (W : Stops C R d)

def Central (A Q : ℤ) (F : Subarcs) : Prop :=
  ∀ i, ∀ p ∈ F i, central A Q (W.gap i) p.1 ∧ central A Q (W.gap i) p.2

theorem sharp_projection (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    (mass : 3*R^2-E*R ≤ (C.disk.card : ℤ)) (u : Window R d A Q)
    {F : Subarcs} (h : Admissible F) (mid : W.Central A Q F) :
    (Q-6*A)*R*(W.projectedLoss F - 2*((C.len : ℤ)-C.box.total)) ≤
      2*Q*((C.box.sites \ C.disk).card : ℤ) := by
  obtain ⟨a,b,ab,bt,between,paid⟩ := W.brackets s per mass u
  have sub : ∀ i, ∀ p ∈ F i, a i ≤ p.1 ∧ p.2 ≤ b i :=
    fun i p hp => ⟨(between i p.1 (mid i p hp).1).1,(between i p.2 (mid i p hp).2).2⟩
  have bound := (W.subarcs s per a b ab bt h sub).2
  exact le_trans (mul_le_mul_of_nonneg_left (by omega) (u.factor s).le) paid

/-- The stronger projection estimate implies the distance estimate with
the same constant. Both bounds here use the manuscript's denominator. -/
theorem projection (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    (mass : 3*R^2-E*R ≤ (C.disk.card : ℤ)) (u : Window R d A Q)
    {F : Subarcs} (h : Admissible F) (mid : W.Central A Q F) :
    (Q-8*A)*R*(W.projectedLoss F - 2*((C.len : ℤ)-C.box.total)) ≤
      2*Q*((C.box.sites \ C.disk).card : ℤ) ∧
    (Q-8*A)*R*(W.distanceLoss F - ((C.len : ℤ)-C.box.total)) ≤
      Q*((C.box.sites \ C.disk).card : ℤ) := by
  have := s.sizes
  have := u.small
  have := u.pos
  have pos : 0 ≤ (Q-8*A)*R := mul_nonneg (by omega) (by omega)
  have limit : (Q-8*A)*R ≤ (Q-6*A)*R :=
    mul_le_mul_of_nonneg_right (by omega) (by omega)
  have a : (Q-8*A)*R*(W.projectedLoss F - 2*((C.len : ℤ)-C.box.total)) ≤
      2*Q*((C.box.sites \ C.disk).card : ℤ) := by
    rcases le_total 0 (W.projectedLoss F - 2*((C.len : ℤ)-C.box.total)) with t|t
    · exact (mul_le_mul_of_nonneg_right limit t).trans (W.sharp_projection s per mass u h mid)
    exact (mul_nonpos_of_nonneg_of_nonpos pos t).trans
      (mul_nonneg (by omega) (Int.natCast_nonneg _))
  refine ⟨a,?_⟩
  linarith only [a,mul_le_mul_of_nonneg_left (W.dominates F) pos]

end Stops

/-- Choose the corner witnesses once, independently of both the
central width and the selected family of disjoint intervals. -/
theorem Circuit.central_arcs (C : Circuit) {E R : ℤ} (he : 10 ≤ E) (hr : 10^18*E ≤ R)
    (per : (C.len : ℤ) ≤ 6*R+E) (mass : 3*R^2-E*R ≤ (C.disk.card : ℤ)) :
    ∃ W : Stops C R (ceilRoot (E*R)),
      (∀ i, W.side i = vec (W.alongDir i)) ∧
      ∀ A Q : ℤ, Window R (ceilRoot (E*R)) A Q →
      ∀ F : Subarcs, Admissible F → W.Central A Q F →
      (Q-8*A)*R*(W.projectedLoss F - 2*((C.len : ℤ)-C.box.total)) ≤
        2*Q*((C.box.sites \ C.disk).card : ℤ) ∧
      (Q-8*A)*R*(W.distanceLoss F - ((C.len : ℤ)-C.box.total)) ≤
        Q*((C.box.sites \ C.disk).card : ℤ) := by
  have s := Scale.of_size he hr
  obtain ⟨W⟩ := C.stops s per mass
  exact ⟨W,fun i => (W.local_table s per i).2.1,fun _ _ u _ h mid => W.projection s per mass u h mid⟩

end TriAPX
