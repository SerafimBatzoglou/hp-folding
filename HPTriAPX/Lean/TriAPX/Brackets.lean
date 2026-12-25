module
public import TriAPX.BandTime

/-! Simultaneous choice of a pair of high vertices on each part and
a bound on their total cost. -/
@[expose] public section
namespace TriAPX.Stops
open Finset

variable {C : Circuit} {E R d A Q : ℤ} (W : Stops C R d)

noncomputable def endDepth (f : Ray × Bool → ℕ) (p : Ray × Bool) :=
  W.depth p.1 (W.sample p.1 (f p))

theorem endpoints (f : Ray × Bool → ℕ) :
    ∑ p, W.endDepth f p =
      ∑ i, (W.depth i (W.sample i (f (i,false))) + W.depth i (W.sample i (f (i,true)))) := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  exact add_comm _ _

variable (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
  (mass : 3*R^2-E*R ≤ (C.disk.card : ℤ)) (u : Window R d A Q)
include s per mass u

theorem pick (p : Ray × Bool) :
    ∃ t ≤ W.duration p.1, earlyLate R (radiusPart R A Q) p.2 t ∧
      (Q-6*A)*R*W.depth p.1 (W.sample p.1 t) ≤
        2*Q*((W.missed (radiusPart R A Q) p).card : ℤ) := by
  have m := u.integer s
  obtain ⟨z,hz,hr,paid⟩ := W.best_end s per mass m p
  obtain ⟨t,ht,e,tm⟩ := W.band_time s per ((C.dense per mass).balanced s) m hz hr
  refine ⟨t,ht,tm,?_⟩
  rw [e]
  have b := mul_le_mul_of_nonneg_right (u.width s p.2) (W.depth_nonneg p.1 (C.rim_subset hr))
  rw [mul_assoc (2*Q)] at b
  exact b.trans (mul_le_mul_of_nonneg_left paid (by have := u.denom; omega))

theorem brackets :
    ∃ a b : Ray → ℕ, (∀ i, a i ≤ b i) ∧ (∀ i, b i ≤ W.duration i) ∧
    (∀ i, ∀ t : ℕ, central A Q (W.gap i) t → a i ≤ t ∧ t ≤ b i) ∧
    (Q-6*A)*R*(∑ i, (W.depth i (W.sample i (a i)) + W.depth i (W.sample i (b i)))) ≤
      2*Q*((C.box.sites \ C.disk).card : ℤ) := by
  choose f bound whenEnd cost using W.pick s per mass u
  let w := radiusPart R A Q
  have ew : 0 < w := by have := (u.integer s).lower; have := s.positive; unfold w; omega
  have low (i : Ray) : 2*(f (i,false) : ℤ) < R-3*w := (whenEnd (i,false)).1 rfl
  have high (i : Ray) : R+3*w < 2*(f (i,true) : ℤ) := (whenEnd (i,true)).2 rfl
  refine ⟨fun i => f (i,false),fun i => f (i,true),?_,fun i => bound (i,true),?_,?_⟩
  · intro i
    have := low i
    have := high i
    dsimp only
    omega
  · intro i t h
    have := s.sizes
    have per_i := W.upper (by omega) per i
    have a : R-3*w ≤ 2*(t : ℤ) ∧ 2*(t : ℤ) ≤ R+3*w :=
      u.time s (W.lower (by omega) i) (by omega) h
    have := low i
    have := high i
    dsimp only
    omega
  have c : ∑ p, ((Q-6*A)*R * W.endDepth f p) ≤
      ∑ p, 2*Q*((W.missed w p).card : ℤ) := sum_le_sum fun p _ => cost p
  rw [←mul_sum,←mul_sum,W.endpoints] at c
  exact c.trans (mul_le_mul_of_nonneg_left (W.total_missed s per mass (u.integer s))
    (by have := u.denom; omega))

end TriAPX.Stops
