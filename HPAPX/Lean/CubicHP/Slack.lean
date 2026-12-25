module

public import CubicHP.RailRank

/-! The prescribed length leaves an even nonnegative slack. Split
    it equally between the last two rises, one on each side. -/
@[expose] public section
namespace CubicHP.Build

namespace Exterior
def shelf (g : ℕ) : ℤ := 100*((g:ℤ)+1)+1
def exitRank (ts : List Placed) (t : Placed) := rank (ts.map Placed.right) t.right
def entryRank (ts : List Placed) (u : Placed) := rank (ts.map Placed.left) u.left
def exitX (m : ℕ) (ts : List Placed) (t : Placed) := 100*((m:ℤ)+1)+1+exitRank ts t
def entryX (ts : List Placed) (u : Placed) := 10+entryRank ts u
def lane (g : ℕ) (ts : List Placed) (t : Placed) := shelf g + 1 + exitRank ts t

def cost (g m : ℕ) (ts : List Placed) (t u : Placed) (y : ℤ) :=
  2*exitX m ts t + 2*entryX ts u - (t.last+1) - 1 + 2*y - t.right.1 - u.left.1 +
    2*lane g ts t - t.right.2 - u.left.2 - 1

def slack (g m : ℕ) (ts : List Placed) (t u : Placed) :=
  (Spell.steps g m t.source u.source : ℤ) - 3 - cost g m ts t u (shelf g+1)

def top (g m : ℕ) (ts : List Placed) (t u : Placed) := shelf g+1+slack g m ts t u/2

variable {g m : ℕ} {ts : List Placed} {t u : Placed} {S : Set Rail}
theorem ranks (n : ts.length = 6*g) (t u : Placed) :
    0 ≤ exitRank ts t ∧ exitRank ts t ≤ 6*(g:ℤ) ∧
    0 ≤ entryRank ts u ∧ entryRank ts u ≤ 6*(g:ℤ) := by
  have h := rank_bounds (ts.map Placed.right) t.right
  have k := rank_bounds (ts.map Placed.left) u.left
  rw [List.length_map] at h k
  unfold exitRank entryRank
  omega

theorem slack_pos (n : ts.length = 6*g) (a : t.Legal g m S) (b : u.Legal g m S) :
    0 ≤ slack g m ts t u := by
  have := ranks n t u
  have := a.low
  obtain ⟨_,_,_,_⟩ := a.right_bound
  obtain ⟨_,_,_,_⟩ := b.left_bound
  unfold slack cost exitX entryX lane shelf Spell.steps
  omega

theorem step_parity (g m : ℕ) (t u : Placed) :
    (Spell.steps g m t.source u.source : ℤ) % 2 =
      ((t.source.white.toNat : ℤ)+u.source.white.toNat)%2 := by
  unfold Spell.steps
  rw [Nat.cast_add,Nat.cast_mul,Int.add_emod,Int.mul_emod]
  cases ht : t.source.white <;> cases hu : u.source.white <;> simp

theorem slack_even (ts : List Placed) (a : t.Legal g m S) (b : u.Legal g m S) :
    slack g m ts t u % 2 = 0 := by
  have := a.even
  have ra := a.output
  have lb := b.input
  have := step_parity g m t u
  unfold Color at ra lb
  unfold slack cost
  omega

theorem exact_cost (ts : List Placed) (a : t.Legal g m S) (b : u.Legal g m S) :
    cost g m ts t u (top g m ts t u) = (Spell.steps g m t.source u.source : ℤ)-3 := by
  have := slack_even ts a b
  unfold top slack cost at *
  omega

end Exterior

end CubicHP.Build
