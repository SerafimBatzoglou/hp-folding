module
public import TriAPX.RackRegion

/-! Clearance of both external leads for arbitrary nonnegative terminal
heights above the slot line. -/
@[expose] public section
namespace TriAPX.Slots.Outer
variable {k : ℕ} {T : ℤ} (A : Outer k T) {z : Site} {l r : ℤ}
local notation "J" => spanBudget k T
local notation "X" => axis (10*T) 0
local notation "Y" => axis (10*T) (16*k-1)

include A in
theorem budget_pos : 0 < J := by have := A.scale; have := A.S.down; omega

def incoming (p : 0 ≤ l) : Lead where
  x := -(25*J)
  y := X
  d := J
  l := l
  r := 0
  gap := by have := A.budget_pos; have := A.extremes.1; omega
  down := A.budget_pos
  left := p
  right := le_rfl

def outgoing (q : 0 ≤ r) : Lead where
  x := Y
  y := 25*J
  d := J
  l := 0
  r := r
  gap := by have := A.budget_pos; have := A.extremes.2.2.2; omega
  down := A.budget_pos
  left := le_rfl
  right := q

variable (p : 0 ≤ l) (q : 0 ≤ r)

theorem leads_clear (m : (A.incoming p).path.visits z) (n : (A.outgoing q).path.visits z) :
    False := by
  have a : z.1 ≤ X := ((A.incoming p).sites m).2.1
  have b : Y ≤ z.1 := ((A.outgoing q).sites n).1
  have := A.S.gap
  have := A.extremes
  omega

theorem enter_core : (A.incoming p).path.Meets A.core := by
  constructor
  · exact (A.incoming p).ends.2.trans A.core_ends.1.symm
  intro z m n
  rw [(A.incoming p).ends.2]
  have g := (A.incoming p).sites m
  simp only [incoming] at g ⊢
  have := A.scale
  have := A.budget_pos
  rcases A.region n with ⟨u,v,_⟩|⟨u,_⟩|⟨_,u⟩
  · rw [abs_lt] at u
    exact Prod.ext (by simp; omega) (by simp; omega)
  · omega
  omega

def entered := (A.incoming p).path.append A.core (A.enter_core p)

theorem leave_core : (A.entered p).Meets (A.outgoing q).path := by
  unfold entered
  constructor
  · rw [Route.append_finish,A.core_ends.2,(A.outgoing q).ends.1]
    rfl
  intro z m n
  rw [Route.append_visits] at m
  rcases m with m|m
  · exact (A.leads_clear p q m n).elim
  rw [Route.append_finish,A.core_ends.2]
  have g := (A.outgoing q).sites n
  simp only [outgoing] at g
  have := A.scale
  have := A.budget_pos
  rcases A.region m with ⟨u,v,_⟩|⟨_,u,_⟩|⟨_,u⟩
  · rw [abs_lt] at u
    exact Prod.ext (by simp; omega) (by simp; omega)
  · omega
  omega

def unitPath := (A.entered p).append _ (A.leave_core p q)

end TriAPX.Slots.Outer
