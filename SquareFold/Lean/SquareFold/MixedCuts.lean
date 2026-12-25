module

public import SquareFold.MixedRows

/-! The exact interval of usable centers between two references
has ranks from Y i through X j - 1, possibly empty. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {S : Finset ℤ} {x v : ℕ → ℤ}
  {f : ℕ → Bool} {a n i j k : ℕ}

def margin (s : Bool) : ℤ := if s then 2 else 4

theorem margins (s : Bool) : 2 ≤ margin s ∧ margin s ≤ 4 := by cases s <;> decide

structure Wheel (X Y : ℕ → ℕ) (n a : ℕ) : Prop where
  period : ∀ i, X (i+n) = X i + a ∧ Y (i+n) = Y i + a
  band : ∀ i, X i ≤ Y i ∧ Y i ≤ X i+2
  step : ∀ i, X i ≤ X (i+1) ∧ Y i ≤ Y (i+1)
  overlap : ∀ i, Y i ≤ X (i+1)+1 ∧ Y i ≤ X (i+2)

namespace Rows
variable (p : Rows b S a n x v f)

noncomputable def X (i : ℕ) := p.centers.cut (v i-2)
noncomputable def Y (i : ℕ) := p.centers.cut (v i+margin (f i))

theorem x_lt : k < p.X j ↔ x k+4 ≤ v j := by
  have := p.parity k j
  rw [X,← not_le,p.centers.cut_le]
  omega

theorem y_le : p.Y i ≤ k ↔ v i + margin (f i) ≤ x k := p.centers.cut_le

theorem wheel : Wheel p.X p.Y n a := by
  have l (i : ℕ) := p.x_lt (j := i) (k := p.X i)
  have r (i : ℕ) := p.y_le (i := i) (k := p.Y i)
  constructor
  · intro i
    have := p.start
    have := p.partners.increasing.monotone (Nat.zero_le i)
    have := margins (f i)
    unfold X Y
    rw [p.partners.period,p.repeatFlag,
        show v i+b.n-2 = v i-2+b.n by omega,add_right_comm (v i) b.n]
    exact ⟨p.centers.cut_period (by omega),p.centers.cut_period (by omega)⟩
  · intro i
    have := margins (f i)
    have := l i
    have := r i
    have := p.centers.gap (show p.X i < p.X i + 1 by omega)
    have := p.centers.gap (show p.X i + 1 < p.X i + 2 by omega)
    exact ⟨le_of_not_gt fun h => by have := p.x_lt.mp h; omega,p.y_le.mpr (by omega)⟩
  · intro i
    have := p.partners.gap (show i < i+1 by omega)
    have := margins (f i)
    have := margins (f (i+1))
    have := r (i+1)
    have := l i
    refine ⟨le_of_not_gt fun h => ?_,p.y_le.mpr (by omega)⟩
    have := p.x_lt.mp h
    have := l (i+1)
    omega
  intro i
  have := margins (f i)
  have := p.partners.gap (show i < i+1 by omega)
  have := p.partners.gap (show i+1 < i+2 by omega)
  have := l (i+1)
  have := l (i+2)
  have := p.centers.gap (show p.X (i+1) < p.X (i+1)+1 by omega)
  exact ⟨p.y_le.mpr (by omega),p.y_le.mpr (by omega)⟩

include p in
theorem room (d : j ≤ i+n) :
    v j ≤ v i + b.n ∧ v j + margin (f j) ≤ v i + margin (f i) + b.n := by
  have := margins (f i)
  have := margins (f j)
  rcases d.lt_or_eq with h|rfl
  · have z := p.partners.gap h
    rw [p.partners.period] at z
    omega
  rw [p.partners.period,p.repeatFlag]
  omega

end Rows
end SquareFold.Mixed
