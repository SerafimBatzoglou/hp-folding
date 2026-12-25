module

public import CubicHP.ProjectedCut

/-! An explicit fixed-port family at every size, from the next power
    of the degree. Zero vertices require no calls to the graph generator. -/
@[expose] public section
namespace CubicHP.Mix

open Expansion
variable {d n : ℕ}

theorem upper (base : 1 < d) (pos : 0 < n) : d^Nat.clog d n ≤ d*n := by
  by_cases h : 1 < n
  · have p := Nat.clog_pos base h
    rw [← Nat.succ_pred_eq_of_pos p,Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self d h).le
  · have : n = 1 := by omega
    subst n
    simpa using base.le

abbrev Powers (d : ℕ) := ∀ j, Moves (Fin (d^j)) (Fin d)

variable (P : Powers d) (base : 1 < d)
def routing (P : Powers d) (base : 1 < d) (n : ℕ) : Port n (d*d) → Port n (d*d) :=
  if h : 0 < n then redirect (upper base h) (P (Nat.clog d n)) else id

theorem routing_inj (n : ℕ) : Function.Injective (routing P base n) := by
  unfold routing
  split
  · exact redirect_inj _ _
  · exact Function.injective_id

theorem all_sizes (big : 5 ≤ d) (mixes : ∀ j, Shrinks (P j) (1/16)) :
    Family (destinations (routing P base)) (2*(d*d)) 1 := by
  constructor
  · exact fun n i => incident_bound _ (routing_inj P base n) i
  intro n U small
  rw [one_mul]
  by_cases pos : 0 < n
  · apply projected (upper base pos) U (P (Nat.clog d n)) _ _ (mixes _) big
      (Nat.le_pow_clog base _) pos small
    intro p
    simp [destinations,routing,pos]
  · omega

def family : Steps (degree*degree) :=
  destinations (routing graphs (by decide +kernel))

theorem family_ok : Family family (2*(degree*degree)) 1 :=
  all_sizes graphs (by decide +kernel) (by decide +kernel) graphs_bound

end CubicHP.Mix
