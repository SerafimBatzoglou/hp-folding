module
public import TriAPX.SweepReturn

/-! Exact coverage, including both ends of the open top gap. -/
@[expose] public section
namespace TriAPX.Sweep
variable (S : Sweep) {z : Site}

theorem fill : S.path.visits z ↔
    gauge z ≤ S.r ∧ -S.r < z.2 ∧ (z.2 = S.r → z.1 ≤ S.a ∨ S.c ≤ z.1) := by
  have q := S.large
  have y := S.pos
  have t := S.fits
  have d := S.gap
  rw [path,Route.connect_visits,S.down.sites,S.up_sites]
  simp only [covers,first,lo,hi,last,gauge,abs_eq_max_neg]
  constructor
  · rintro (⟨i,l,h,e,u,v⟩|⟨i,l,h,e,u⟩|⟨e,u,v⟩)
    · split at u <;> omega
    · omega
    omega
  intro h
  by_cases a : z.1 = max (-S.r) (-(S.r-z.2))
  · exact Or.inr (Or.inl ⟨S.r-z.2,by omega,by omega,by omega,a⟩)
  by_cases b : z.2 = S.r ∧ z.1 ≤ S.a
  · exact Or.inr (Or.inr (by omega))
  exact Or.inl ⟨S.r-z.2,by omega,by omega,by omega,by split <;> omega,by omega⟩

theorem shift_length (U : Sweep) (size : S.r = U.r) (gap : S.c-S.a = U.c-U.a) :
    S.path.len = U.path.len := by
  rw [S.length,U.length,size,gap]

end TriAPX.Sweep
