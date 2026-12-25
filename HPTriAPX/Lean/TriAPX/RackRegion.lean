module
public import TriAPX.Lead

/-! Three regions suffice to control the whole rack. Below the slot
line and above the disk all sites lie strictly between the free slots. -/
@[expose] public section
namespace TriAPX.Slots.Outer
variable {k : ℕ} {T : ℤ} (A : Outer k T) {z : Site}
local notation "J" => spanBudget k T
local notation "X" => axis (10*T) 0
local notation "Y" => axis (10*T) (16*k-1)

include A in
theorem extremes : -J < X ∧ X < 0 ∧ A.S.w < Y ∧ Y < J := by
  have e := A.live
  have p := A.rack.pos
  have l := slot_limit (i := 0) (by omega : 0 < 16*k) (show 1 ≤ T by omega)
  have r := slot_limit (i := 16*k-1) (by omega : 16*k-1 < 16*k) (show 1 ≤ T by omega)
  have t := mono (i := 0) (j := 3) A.pitch_pos (by decide)
  rw [show axis (10*T) 3 = 0 by simp [axis]] at t
  rw [A.width]
  simp only [abs_eq_max_neg] at l r
  exact ⟨by omega,t,mono A.pitch_pos (by omega),by omega⟩

theorem region (h : A.core.visits z) :
    (|z.1| < J ∧ 0 ≤ z.2 ∧ z.2 < J) ∨
    (X < z.1 ∧ z.1 < Y ∧ -A.S.K ≤ z.2 ∧ z.2 ≤ 0) ∨
    (gauge (z-A.S.center) ≤ A.S.R ∧ z.2 ≤ -A.S.K) := by
  rcases A.cover h with ⟨i,t,m⟩|⟨i,a,b,m⟩
  · exact .inl ((A.rack.unit i t).inside m)
  right
  obtain ⟨_,f,g,_⟩ := A.extremes
  have := A.S.gap
  rcases A.classify a b with ⟨_,q⟩|⟨_,q⟩|⟨s,q⟩ <;> rw [q] at m
  · rcases A.inset.cases_of m with ⟨e,l,u⟩|e
    · have := A.inset.left
      have := A.inset.right
      have := A.inset.gap
      exact .inl ⟨by omega,by omega,l,u⟩
    exact .inr ⟨(A.inset.sites.mp e).1.le,(A.inset.below e).le⟩
  · rcases A.S.cases_of m with ⟨e,l,u⟩|⟨e,l,_⟩
    · exact .inl ⟨by omega,by omega,l,u⟩
    exact .inr ⟨e.le,l⟩
  have p := s.clear (x := 0) (by simp [reserved])
  have r := s.clear (x := 16*k-1) (by simp [reserved])
  have := s.ends
  obtain ⟨l,u,_,v,_⟩ := under_sites ((s.sites A.pitch_pos z).mp m)
  have w := (s.inside A.pitch_pos m).2
  rw [abs_lt] at w
  have := A.scale
  have := A.S.down
  exact .inl ⟨lt_of_lt_of_le (mono A.pitch_pos (by omega)) l,
    lt_of_le_of_lt u (mono A.pitch_pos (by omega)),by omega,v⟩

end TriAPX.Slots.Outer
