module
public import TriAPX.UnitTrace

/-! The region occupied by a complete unit. Only the two port columns
can approach the top of the unit. -/
@[expose] public section
namespace TriAPX.Slots.Outer
variable {k : ℕ} {T l r : ℤ} (A : Outer k T) (p : 0 ≤ l) (q : 0 ≤ r) {z : Site}
local notation "J" => spanBudget k T
local notation "K" => A.S.K
local notation "e₀" => 25*J

def center : Site := (-A.S.a,-3*K-A.S.R)

theorem zones (m : (A.draw p q).visits z) :
    gauge (z-A.center) ≤ A.S.R ∨
    (|z.1| ≤ e₀ ∧ -3*K ≤ z.2 ∧
      (z.2 < J-2*K ∨ (z.1 = -e₀ ∧ z.2 ≤ l-2*K) ∨ (z.1 = e₀ ∧ z.2 ≤ r-2*K))) := by
  have s := A.scale
  have u := A.budget_pos
  obtain ⟨a,b,c,d⟩ := A.extremes
  have g := A.S.gap
  rw [draw,Route.shifted,unitPath,Route.append_visits,entered,Route.append_visits] at m
  rw [abs_le]
  rcases m with (m|m)|m
  · have t := (A.incoming p).sites m
    simp only [incoming,base,Prod.fst_sub,Prod.snd_sub] at t
    right; omega
  · rcases A.region m with h|h|⟨h,_⟩
    · simp only [abs_lt,base,Prod.fst_sub,Prod.snd_sub] at h
      right; omega
    · simp only [base,Prod.fst_sub,Prod.snd_sub] at h
      right; omega
    left
    rw [sub_sub,show A.base + A.S.center = A.center by
      simp only [base,Hex.Shell.center,center,Prod.mk_add_mk]
      congr 1 <;> omega] at h
    exact h
  have t := (A.outgoing q).sites m
  simp only [outgoing,base,Prod.fst_sub,Prod.snd_sub] at t
  right; omega

theorem disk_range (m : gauge (z-A.center) ≤ A.S.R) :
    |z.1+A.S.a| ≤ A.S.R ∧ -3*K-2*A.S.R ≤ z.2 ∧ z.2 ≤ -3*K ∧ 3*K-A.S.a ≤ z.1-z.2 := by
  rw [gauge_le] at m
  simp only [center,Prod.fst_sub,Prod.snd_sub] at m
  rw [abs_le]
  omega

end TriAPX.Slots.Outer
