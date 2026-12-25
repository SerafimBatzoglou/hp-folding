module
public import TriAPX.UnitZone

/-! The local unit meets the baseline only at its ports. The ordinary
frame lies strictly in its sector, touching the small ball only at the ports. -/
@[expose] public section
namespace TriAPX.Slots.Outer
variable {k : ℕ} {T : ℤ} (A : Outer k T) {z : Site}
local notation "J" => spanBudget k T
local notation "K" => A.S.K
local notation "e₀" => 25*J

def slide := A.draw (l := 2*K) (r := 2*K)
  (by have := A.S.down; omega) (by have := A.S.down; omega)

theorem slide_ends : A.slide.start = (-e₀,0) ∧ A.slide.finish = (e₀,0) := by
  unfold slide
  rw [(A.ports _ _).1,(A.ports _ _).2,sub_self]
  exact ⟨rfl,rfl⟩

theorem slide_clear (m : A.slide.visits z) :
    (gauge (z-A.center) ≤ A.S.R ∨ (|z.1| ≤ e₀ ∧ -3*K ≤ z.2)) ∧
    z.2 ≤ 0 ∧ (z.2 = 0 ↔ z = A.slide.start ∨ z = A.slide.finish) := by
  rw [A.slide_ends.1,A.slide_ends.2]
  have := A.scale
  have := A.S.down
  unfold slide at m
  rcases A.zones _ _ m with h|⟨x,y,t⟩
  · have := A.disk_range h
    refine ⟨.inl h,by omega,fun _ => by omega,?_⟩
    rintro (rfl|rfl) <;> rfl
  refine ⟨.inr ⟨x,y⟩,by omega,?_,?_⟩
  · intro h
    rcases t with u|⟨u,_⟩|⟨u,_⟩
    · omega
    · exact .inl (Prod.ext u h)
    exact .inr (Prod.ext u h)
  rintro (rfl|rfl) <;> rfl

theorem slide_box (wide : e₀ ≤ 2*A.S.R) (m : A.slide.visits z) :
    |z.1| ≤ 2*A.S.R ∧ -3*K-2*A.S.R ≤ z.2 ∧ z.2 ≤ 0 := by
  have := A.S.left
  have := A.S.right
  have := A.S.gap
  obtain ⟨h,u,_⟩ := A.slide_clear m
  rcases h with h|h
  · obtain ⟨a,b,c,_⟩ := A.disk_range h
    rw [abs_le] at a ⊢
    omega
  omega

def framePath := A.draw (l := K) (r := K+e₀)
  A.S.down.le (by have := A.S.down; have := A.budget_pos; omega)

theorem frame_ends : A.framePath.start = (-e₀,-K) ∧ A.framePath.finish = (e₀,e₀-K) := by
  unfold framePath
  rw [(A.ports _ _).1,(A.ports _ _).2]
  exact ⟨Prod.ext rfl (by simp; omega),Prod.ext rfl (by simp; omega)⟩

theorem sector (flush : A.S.a = 0) (m : A.framePath.visits z) :
    K-e₀ ≤ -z.2 ∧ K-e₀ ≤ z.1-z.2 ∧
    (gauge z ≤ K ↔ z = A.framePath.start ∨ z = A.framePath.finish) := by
  rw [A.frame_ends.1,A.frame_ends.2,gauge_le]
  have := A.scale
  have := A.S.down
  unfold framePath at m
  rcases A.zones _ _ m with h|⟨x,y,t⟩
  · have := A.disk_range h
    refine ⟨by omega,by omega,fun _ => by omega,?_⟩
    rintro (rfl|rfl) <;> simp only <;> omega
  rw [abs_le] at x
  refine ⟨by omega,by omega,?_,?_⟩
  · intro b
    rcases t with u|⟨u,v⟩|⟨u,v⟩
    · omega
    · exact .inl (Prod.ext u (by simp; omega))
    exact .inr (Prod.ext u (by simp; omega))
  rintro (rfl|rfl) <;> simp only <;> omega

end TriAPX.Slots.Outer
