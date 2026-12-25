module

public import CubicHP.Spread

/-! The rectangle implication at arbitrary prefixes. Empty terminal
entries are allowed. Supply spread costs at most three per extra site. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan

def score (r : Row) (s : Fin 4) (n : ℕ) := best r 0 s.val n

namespace Rect
variable {r : Row} {b : Fin 2} {flag : Bool} {s : Fin 4}
  {x d n t : ℕ}

theorem nonempty (a : Short r b flag) (e : d ≤ n) (l : n < r.len)
    (last : 0 < r.y n) (room : x + sites (t+3*(n-d)) ≤ d)
    (targets : r.mass d + supply (t+3*(n-d)) < r.mass (n+1)) :
    score r s x + t < score r s (n+1) := by
  let u := (s.val + emitted (optimize r 0 s.val x))%4
  have inc := exceed a (s := u) (by unfold u; omega) e l last room targets
  have p := optimized r (0+x) u (n+1-x)
  have h := continuation (r := r) (n := x) s.isLt p
  rw [show x+(n+1-x) = n+1 by omega,Nat.zero_add] at h
  change best r 0 s.val x + best r x u (n+1-x) ≤ best r 0 s.val (n+1) at h
  unfold score
  omega

theorem full (a : Short r b flag) (e : d ≤ n) (l : n < r.len)
    (room : x + sites (t+3*(n-d)) ≤ d)
    (targets : r.mass d + supply (t+3*(n-d)) < r.mass (n+1)) :
    score r s x + t < score r s (n+1) := by
  induction n with
  | zero =>
    have : d = 0 := by omega
    subst d
    exact nonempty a e l (by unfold Row.y; omega) room targets
  | succ n ih =>
    by_cases pos : 0 < r.y (n+1)
    · exact nonempty a e l pos room targets
    have same : r.mass (n+1+1) = r.mass (n+1) := by
      have := a.sorted (n+1) l
      unfold Row.y at pos
      omega
    change r.mass d + supply (t+3*(n+1-d)) < r.mass (n+1+1) at targets
    rw [same] at targets
    have h : d ≤ n := by
      by_contra! f
      rw [show d = n+1 by omega] at targets
      omega
    have q := mono (show t+3*(n-d) ≤ t+3*(n+1-d) by omega)
    change x + sites (t+3*(n+1-d)) ≤ d at room
    exact (ih h (by omega) (by omega) (by omega)).trans_le
      (monotone r 0 s.isLt (Nat.le_succ _))

/-- For a pool from site d through site n, either too few sites
are available up through d or the pool contains too few secondaries. -/
def Rule (r : Row) (s : Fin 4) :=
  ∀ x d n, x ≤ d → d ≤ n → n < r.len →
    let t := score r s (n+1) - score r s x + 3*(n-d)
    d+1-x ≤ sites t ∨ r.mass (n+1) - r.mass d ≤ supply t

theorem rule (a : Short r b flag) (s : Fin 4) : Rule r s := by
  intro x d n _ e l
  dsimp only
  by_contra! z
  have h := full a (x := x) (t := score r s (n+1) - score r s x) (s := s) e l
    (by omega) (by omega)
  omega

theorem mark (h : Rule r s) (e : x ≤ n) (l : n < r.len) :
    let t := score r s (n+1) - score r s x
    n+1-x ≤ sites t ∨ r.y n ≤ supply t := by
  simpa only [Nat.sub_self,Nat.mul_zero,Nat.add_zero,Row.y] using h x n n e le_rfl l

end Rect
end CubicHP.Ratio.LocalPlan
