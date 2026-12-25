module

public import SquareHP.ConnectorRuns

/-! No unintended meeting between any arm and any exterior path. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program.Rows
open Draw
variable {s : Size} {B : s.Program} {v : Positions} {T : Regions}
  (r : B.Rows v T) {t k : ℕ} {p : Site}
include r

theorem seam (ht : t < 21) (hk : k ≤ 21) (u : T (row t) p) (w : B.connector k p) :
    (k = t ∧ p = B.armIn t) ∨ (k = t+1 ∧ p = B.armOut t) := by
  obtain ⟨a,b,c,d⟩ := r.room _ (Nat.le_of_lt_succ (row_range ht).1) p u
  rcases B.port_meets hk w a b c with ⟨h,e⟩|⟨j,rfl,e⟩
  · have hgt := d (by rw [e,armIn]; dsimp; split <;> simp)
    rw [e] at hgt
    have same := row_inj h ht (Int.ofNat_inj.mp hgt)
    subst k
    exact .inl ⟨rfl,e⟩
  have hgt := d (by rw [e,armOut]; dsimp; split <;> simp)
  rw [e] at hgt
  have same := row_inj hk ht (Int.ofNat_inj.mp hgt)
  subst j
  exact .inr ⟨rfl,e⟩

theorem different (ht : t < 21) (hk : k < 21) (u : T (row t) p) (w : T (row k) p) : t = k :=
  row_inj ht hk (r.exclusive _ (Nat.le_of_lt_succ (row_range ht).1) _
    (Nat.le_of_lt_succ (row_range hk).1) p u w)

end SquareHP.Rails.Size.Program.Rows
