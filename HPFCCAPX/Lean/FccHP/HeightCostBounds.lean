module

public import FccHP.HeightCostSearch

/-! At every visited level the rate, width and packet count are bounded in terms of the number of names. Below the root this also bounds the branching factor. -/
@[expose] public section
namespace FccHP.HeightCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ}

theorem rate_le (r : ℕ) : Monotone (rate r) :=
  monotone_nat_of_le_succ fun k => by rw [rate]; exact Nat.le_self_pow (by decide) _

theorem packets_le (r : ℕ) : Monotone (packets r) :=
  monotone_nat_of_le_succ fun k => by
    rw [packets]
    exact Nat.le_mul_of_pos_left _ (by unfold arity; positivity)

theorem rate_bound (big : Large r) (h : K ≤ height big N) :
    rate r K ≤ r^8 + N*N := by
  have p := width_upper big N
  have q : rate r (height big N) ≤ Coding.width r (height big N) :=
    Nat.le_self_pow (by decide : 4 ≠ 0) _
  rw [pow_two N] at p
  exact ((rate_le r h).trans q).trans (p.trans (by omega))

theorem packets_bound (big : Large r) (h : K ≤ height big N) :
    packets r K ≤ 2^(2*r) + N :=
  (packets_le r h).trans ((packet_upper big N).trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)))

theorem arity_bound (big : Large r) (h : K < height big N) :
    arity r K ≤ 2^(2*r) + N := by
  have p := packets_bound big (show K+1 ≤ height big N from h)
  rw [packets] at p
  exact (Nat.le_mul_of_pos_right _ (packets_pos _ _)).trans p

end FccHP.HeightCost
