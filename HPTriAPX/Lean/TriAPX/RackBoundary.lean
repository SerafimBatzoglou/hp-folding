module
public import TriAPX.BoundaryLeg

/-! The L connection at the actual cut of the rack, with clearance
from all short joins for every permitted horizontal displacement. -/
@[expose] public section
namespace TriAPX.Slots
variable {k i : ℕ} {T : ℤ}

structure Outer (k : ℕ) (T : ℤ) where
  rack : Rack k T
  live : 0 < k
  S : Hex.Shell
  width : S.w = axis (10*T) (14*k)
  scale : S.K = 100*spanBudget k T

namespace Outer
variable (A : Outer k T) {z : Site}

include A

theorem pitch_pos : 0 < 10*T := by have := A.rack.pos; omega
theorem later : 7*k < 8*k := by have := A.live; omega
theorem earlier : 7*k-1 < 8*k := by have := A.live; omega

theorem thin : A.S.w < spanBudget k T := by
  rw [A.width]
  have e := A.live
  have p := A.rack.pos
  have b := slot_limit (i := 14*k) (by omega : 14*k < 16*k) (show 1 ≤ T by omega)
  rw [abs_eq_max_neg] at b
  omega

theorem endpoints :
    A.S.boundary.start = (axis (10*T) (arm k (7*k-1) true),0) ∧
    A.S.boundary.finish = (axis (10*T) (arm k (7*k) false),0) := by
  obtain ⟨_,_,_,_,l,v⟩ := openings A.live
  unfold start at l
  unfold finish at v
  rw [l,v,A.S.endpoints.1,A.S.endpoints.2,A.width]
  simp [axis]

theorem avoid (h : Short k i) (l : A.S.boundary.visits z) (s : (A.rack.join i h).visits z) :
    False := by
  have t := A.S.gap
  have y := (h.inside A.pitch_pos s).2
  have u := A.scale
  have := A.thin
  rcases A.S.cases_of l with ⟨a,_⟩|a
  · have b := (h.sites A.pitch_pos z).mp s
    rcases a with a|a
    · apply h.free (n := 3) (by simp [reserved]) b
      simp [axis,a]
    exact h.free (n := 14*k) (by simp [reserved]) b (a.trans A.width)
  rw [abs_lt] at y
  omega

theorem touch (h : i < 8*k) (l : A.S.boundary.visits z) (m : (A.rack.visit i h).visits z) :
    (i = 7*k-1 ∧ z = A.S.boundary.start) ∨ (i = 7*k ∧ z = A.S.boundary.finish) := by
  have d := A.S.down
  have p := ((A.rack.unit i h).footprint m).2.2.1
  have a : z = A.S.boundary.start ∨ z = A.S.boundary.finish := by
    rw [A.S.endpoints.1,A.S.endpoints.2]
    rcases A.S.cases_of l with ⟨e,u,v⟩|e
    · rcases e with e|e
      · exact Or.inl (Prod.ext e (by simp; omega))
      exact Or.inr (Prod.ext e (by simp; omega))
    omega
  have b : z.2 = 0 := by rw [A.S.endpoints.1,A.S.endpoints.2] at a; rcases a with rfl|rfl <;> rfl
  obtain ⟨o,t⟩ := (A.rack.unit i h).bottom _ m b
  change z = (axis (10*T) (arm k i o),0) at t
  have inj : Function.Injective (axis (10*T)) :=
    (show StrictMono _ from fun _ _ e => mono A.pitch_pos e).injective
  rcases a with a|a
  · have g := inj (congrArg Prod.fst (t.symm.trans (a.trans A.endpoints.1)))
    exact Or.inl ⟨(arm_inj h A.earlier g).1,a⟩
  have g := inj (congrArg Prod.fst (t.symm.trans (a.trans A.endpoints.2)))
  exact Or.inr ⟨(arm_inj h A.later g).1,a⟩

end Outer
end TriAPX.Slots
