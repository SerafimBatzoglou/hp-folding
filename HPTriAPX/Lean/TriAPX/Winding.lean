module
public import TriAPX.Compass

/-! An integer potential on elementary triangular faces. Start at
the far right and integrate across each row. Conservation gives the
vertical recurrence, hence the jumps across all lattice edges. -/
@[expose] public section
namespace TriAPX.Flow
variable (F : Flow)

def A (x y : ℤ) : ℤ :=
  if x < F.east then A (x+1) y + F.D (x+1) y + F.N (x+1) y else 0
termination_by (F.east-x).toNat
decreasing_by omega

def B (x y : ℤ) := F.A x y - F.E x y

theorem right (x y : ℤ) (h : F.east ≤ x) : F.A x y = 0 := by
  rw [A,ite_eq_right (not_lt.mpr h)]

theorem across (x y : ℤ) : F.A (x-1) y = F.A x y + F.D x y + F.N x y := by
  by_cases h : x-1 < F.east
  · rw [A,ite_eq_left h,sub_add_cancel]
  rw [F.right _ _ (by omega),F.right _ _ (by omega)]
  unfold D N
  rw [F.stop _ (by dsimp; omega),F.stop _ (by dsimp; omega)]
  omega

theorem vertical (x y : ℤ) : F.B x y = F.A x (y-1) + F.D x (y-1) := by
  by_cases h : F.east < x
  · unfold B
    rw [F.right _ _ (by omega),F.right _ _ (by omega)]
    unfold E D
    rw [F.stop _ h,F.stop _ h]
    omega
  have t := vertical (x+1) y
  have u := F.conservation (x+1) y
  have p := F.across (x+1) y
  have q := F.across (x+1) (y-1)
  simp [B] at t u p q ⊢
  omega
termination_by (F.east+1-x).toNat
decreasing_by omega

/-- Face immediately to the left of the ray starting at z. -/
def face (z : Site) : Ray → ℤ
  | 0 => F.A z.1 z.2
  | 1 => F.B z.1 (z.2+1)
  | 2 => F.A (z.1-1) z.2
  | 3 => F.B (z.1-1) z.2
  | 4 => F.A (z.1-1) (z.2-1)
  | 5 => F.B z.1 z.2

theorem transport (z : Site) (i : Ray) :
    F.face z i = F.face (move z i) (before (opp i)) := by
  fin_cases i <;>
    simp [before,opp,face,move,vec,← sub_eq_add_neg]

theorem jump (z : Site) (i : Ray) :
    F.face z i - F.face z (before i) = F.val z (move z i) := by
  rcases z with ⟨x,y⟩
  have t := F.vertical x y
  have u := F.vertical x (y+1)
  have v := F.vertical (x-1) y
  have p := F.across x y
  have q := F.across x (y-1)
  simp only [B,E,D,N] at t u v p q
  simp at t u v q
  have h₃ := F.skew (x,y) (x-1,y)
  have h₄ := F.skew (x,y) (x-1,y-1)
  have h₅ := F.skew (x,y) (x,y-1)
  fin_cases i <;>
    simp [before,face,move,vec,B,E,← sub_eq_add_neg] <;> omega

end TriAPX.Flow
