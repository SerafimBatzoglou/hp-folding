module
public import TriAPX.PocketPath

/-! Characterize all visited sites. Count directly from the walk,
without assuming that its length is the area it is meant to cover. -/
@[expose] public section
namespace TriAPX.Pocket
variable (A : Pocket)

def omitted (z : Site) :=
  (z.2 = A.r-A.H ∧ A.b+1 < z.1) ∨
  (z.2 = A.r-A.H-1 ∧ -A.H-1 < z.1) ∨
  (z.2 = -A.r ∧ -A.c < z.1)

theorem fill (z : Site) : A.path.visits z ↔
    gauge z ≤ A.r ∧ ¬A.box z ∧ ¬A.omitted z := by
  have := A.order
  have := A.left
  have := A.right
  have := A.low
  have := A.high
  have := A.endPos
  rw [path,Route.connect_visits,A.upper_sites,lower,Route.connect_visits,A.deep_sites,
    A.bottom_sites]
  simp only [box,omitted,gauge,abs_eq_max_neg]
  omega

def area := A.H*(A.b-A.l+1)
def waste := (A.r-A.b-1)+(A.r+A.H+1)+A.c

theorem length : A.path.len+1 = 3*A.r^2+3*A.r+1-A.area-A.waste := by
  obtain ⟨e,w⟩ := A.side_lengths
  have g := A.deep_length
  change A.east.all.path.len+1+(A.b-A.l+2+A.H)+1+A.west.all.path.len+1+
    (A.l-1+A.H)+1+(A.deep.all.path.len+1+(A.r-A.c))+1 = _
  unfold area waste
  linarith

theorem shortfall : 0 ≤ A.waste ∧ A.waste < 4*(A.r+1) := by
  have := A.order
  have := A.left
  have := A.right
  have := A.low
  have := A.high
  have := A.endPos
  have := A.endFit
  unfold waste
  omega

theorem mass {E R : ℤ} (size : R = A.r+1) (big : 10 ≤ E)
    (small : 10*A.area ≤ E*R) : 3*R^2-E*R < A.path.len+1 := by
  have g : 0 < R := by have := A.high; have := A.low; omega
  have h := mul_le_mul_of_nonneg_right big g.le
  have w := A.shortfall.2
  rw [A.length]
  subst R
  linarith

end TriAPX.Pocket
