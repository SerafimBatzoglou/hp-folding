module

public import FccHP.MixReject

/-! Apply the walk bound to arbitrary marked ports in the actual degree-bounded family.
The last theorem leaves the first-moment and support hypotheses explicit. -/
@[expose] public section
namespace FccHP.Mix
open Expander
def K : ℚ := 64 * base

theorem numeric : 1 < K ∧ factor*K^2 ≤ (K-1)^2 := by
  norm_num [factor,K,base]

variable {n : ℕ} (P Q : Equiv.Perm (Fin n × Fin degree))

abbrev Tags := Ports (Fin degree)
abbrev Start (n : ℕ) (m : ℕ) := Fin n × Path Tags m

def full (u : Fin n × Tags → Bool) (m : ℕ) (w : Start n m) :=
  hits (regular (global n) P Q) (mark u) m w.1 w.2

theorem full_energy (hn : 0 < n) (u : Fin n × Tags → Bool) (m : ℕ) :
    energy (full P Q u m) ≤ (1+2*K)*m*avg (mark u) + ((m:ℚ)*avg (mark u))^2 := by
  let : NeZero n := ⟨hn.ne'⟩
  exact count_moment _ (mixing hn P Q) factor_range.1.le numeric.1 numeric.2 u m

theorem from_first {J : Type} [Fintype J] [Nonempty J]
    (hn : 0 < n) (u : Fin n × Tags → Bool) (t : ℕ) (a : ℚ)
    (r : Start n (2*t) × J → Bool) (y : Start n (2*t) × J → ℚ)
    (support : ∀ w, r w = false → y w = 0)
    (subcount : ∀ w, 0 ≤ y w ∧ y w ≤ full P Q u (2*t) w.1)
    (first_bound : t*avg (mark u) ≤ a*avg y) :
    min 1 (t*avg (mark u)) ≤ a^2 * avg (flag r) * (2*(1+2*K)+4) := by
  have d : 0 ≤ avg (mark u) := Finset.expect_nonneg fun i _ => by unfold mark; split <;> norm_num
  have k := numeric.1
  apply reject r y (by positivity) (by linarith) support first_bound
  have rb : energy y ≤ energy (fun w : Start n (2*t) × J => full P Q u (2*t) w.1) := by
    apply avg_le
    intro w
    obtain ⟨o,l⟩ := subcount w
    exact (sq_le_sq₀ o (o.trans l)).mpr l
  rw [lifted] at rb
  apply (rb.trans (full_energy P Q hn u (2*t))).trans_eq
  push_cast
  ring

end FccHP.Mix
