module
public import TriAPX.Joint

/-! The fine metric estimate of Section 5 at every pair of lattice
times in a central arc. No preferred choice of origin is required. -/
@[expose] public section
namespace TriAPX
open Finset

def oneArc (i : Ray) (a b : ℕ) : Subarcs := fun j => if j = i then {(a,b)} else ∅

theorem one_admissible (i : Ray) {a b : ℕ} (le : a ≤ b) :
    Admissible (oneArc i a b) := by
  constructor
  · intro j p hp
    by_cases e : j = i
    · simp only [oneArc,ite_eq_left e,mem_singleton] at hp
      exact hp.symm ▸ le
    simp [oneArc,e] at hp
  intro j p hp q hq ne
  by_cases e : j = i
  · simp only [SetLike.mem_coe,oneArc,ite_eq_left e,mem_singleton] at hp hq
    exact (ne (hp.trans hq.symm)).elim
  simp [oneArc,e] at hp

namespace Stops
variable {C : Circuit} {E R d : ℤ} (W : Stops C R d)

theorem one_price (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    (mass : 3*R^2-E*R ≤ (C.disk.card : ℤ)) (i : Ray) {a b : ℕ} (le : a ≤ b)
    (ca : central 1 100 (W.gap i) a) (cb : central 1 100 (W.gap i) b) :
    W.loss i (Ico a b) < 5*E := by
  have mid : W.Central 1 100 (oneArc i a b) := by
    intro j p hp
    by_cases e : j = i
    · simp only [oneArc,ite_eq_left e,mem_singleton] at hp
      rw [e,hp]
      exact ⟨ca,cb⟩
    simp [oneArc,e] at hp
  have q := W.central_price s per mass (one_admissible i le) mid
  rw [projectedLoss,sum_eq_single i] at q
  · rw [W.interval_loss i le]
    simpa only [oneArc,ite_true,sum_singleton,displacement] using q
  · intro j _ ne
    simp [oneArc,ne]
  simp

theorem wrong_count (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    (mass : 3*R^2-E*R ≤ (C.disk.card : ℤ)) (i : Ray) {a b : ℕ} (le : a ≤ b)
    (ca : central 1 100 (W.gap i) a) (cb : central 1 100 (W.gap i) b) :
    ((W.wrong i a b).card : ℤ) < 5*E :=
  (W.charged i a b).trans_lt (W.one_price s per mass i le ca cb)

theorem register (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    (mass : 3*R^2-E*R ≤ (C.disk.card : ℤ)) (i : Ray) {a b : ℕ}
    (ca : central 1 100 (W.gap i) a) (cb : central 1 100 (W.gap i) b) :
    gauge (W.sample i b - (W.sample i a + scaleSite ((b : ℤ)-a) (W.side i))) < 5*E := by
  rw [W.relative s per]
  rcases le_total a b with le|le
  · exact (W.drift i le).trans_lt (W.one_price s per mass i le ca cb)
  rw [gauge_flip]
  exact (W.drift i le).trans_lt (W.one_price s per mass i le cb ca)

end Stops
end TriAPX
