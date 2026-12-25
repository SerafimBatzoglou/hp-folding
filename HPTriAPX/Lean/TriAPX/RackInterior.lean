module
public import TriAPX.InnerLegs

/-! Attach the inner path at the two prescribed rack slots. -/
@[expose] public section
namespace TriAPX.Slots.Outer
variable {k i : ℕ} {T : ℤ} (A : Outer k T) {z : Site}

def inset : Hex.Inset A.S where
  x := axis (10*T) (4*k)
  y := axis (10*T) (14*k-1)
  left := by
    have a := A.live
    have h := mono (i := 3) (j := 4*k) A.pitch_pos (by omega)
    rwa [show axis (10*T) 3 = 0 by simp [axis]] at h
  gap := mono A.pitch_pos (by have := A.live; omega)
  right := by rw [A.width]; exact mono A.pitch_pos (by have := A.live; omega)

include A in
theorem preG : 6*k-1 < 8*k := by have := A.live; omega
include A in
theorem postG : 6*k < 8*k := by have := A.live; omega

theorem inner_ends :
    A.inset.path.start = (axis (10*T) (arm k (6*k-1) true),0) ∧
    A.inset.path.finish = (axis (10*T) (arm k (6*k) false),0) := by
  obtain ⟨_,_,p,q,_⟩ := openings A.live
  unfold start at p
  unfold finish at q
  rw [p,q]
  exact A.inset.path_ends

theorem inner_length : A.inset.path.len =
    3*A.S.R^2-4*A.S.R+3+2*(100*spanBudget k T)-
      (axis (10*T) (14*k-1)-axis (10*T) (4*k)) := by
  rw [A.inset.length,A.scale]
  rfl

theorem inner_mass : 3*A.S.R^2-4*A.S.R ≤ A.inset.path.len-1 := by
  rw [A.inset.length]
  have := A.inset.right
  have := A.inset.left
  have := A.thin
  have := A.S.gap
  have := A.scale
  omega

theorem inner_avoid (h : Short k i) (m : A.inset.path.visits z)
    (s : (A.rack.join i h).visits z) : False := by
  rcases A.inset.cases_of m with ⟨x,_⟩|x
  · have t := (h.sites A.pitch_pos z).mp s
    rcases x with a|a
    · exact h.free (n := 4*k) (by simp [reserved]) t a
    exact h.free (n := 14*k-1) (by simp [reserved]) t a
  have g := A.inset.below x
  have y := (h.inside A.pitch_pos s).2
  rw [abs_lt] at y
  have := A.scale
  have := A.S.down
  omega

theorem inner_touch (h : i < 8*k) (l : A.inset.path.visits z) (m : (A.rack.visit i h).visits z) :
    (i = 6*k-1 ∧ z = A.inset.path.start) ∨ (i = 6*k ∧ z = A.inset.path.finish) := by
  have d := A.S.down
  have p := ((A.rack.unit i h).footprint m).2.2.1
  have a : z = A.inset.path.start ∨ z = A.inset.path.finish := by
    rw [A.inset.path_ends.1,A.inset.path_ends.2]
    rcases A.inset.cases_of l with ⟨e,_,v⟩|e
    · rcases e with e|e
      · exact Or.inr (Prod.ext e (by simp; omega))
      exact Or.inl (Prod.ext e (by simp; omega))
    have := A.inset.below e
    omega
  have b : z.2 = 0 := by rw [A.inner_ends.1,A.inner_ends.2] at a; rcases a with rfl|rfl <;> rfl
  obtain ⟨o,t⟩ := (A.rack.unit i h).bottom _ m b
  change z = (axis (10*T) (arm k i o),0) at t
  have inj : Function.Injective (axis (10*T)) :=
    (show StrictMono _ from fun _ _ e => mono A.pitch_pos e).injective
  rcases a with a|a
  · have g := inj (congrArg Prod.fst (t.symm.trans (a.trans A.inner_ends.1)))
    exact Or.inl ⟨(arm_inj h A.preG g).1,a⟩
  have g := inj (congrArg Prod.fst (t.symm.trans (a.trans A.inner_ends.2)))
  exact Or.inr ⟨(arm_inj h A.postG g).1,a⟩

end TriAPX.Slots.Outer
