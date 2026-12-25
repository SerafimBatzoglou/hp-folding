module

public import HP3D.Face

/-! Straight motion along a face coordinate and the two possible signs
of an outward ladder. -/
@[expose] public section
namespace HP3D.Grid

theorem Reach.line {s : Set Cell} (f : ℤ → Cell) (step : ∀ i, Step (f i) (f (i+1)))
    {a b : ℤ} (le : a ≤ b) (inside : ∀ i, a ≤ i → i ≤ b → f i ∈ s) :
    Reach s (f a) (f b) := by
  suffices ∀ n : ℕ, a+n ≤ b → Reach s (f a) (f (a+n)) by
    simpa only [show a + ((b-a).toNat : ℤ) = b by omega] using this (b-a).toNat (by omega)
  intro n
  induction n with
  | zero => intro _; simpa using Reach.refl (inside a le_rfl le)
  | succ n ih =>
    intro h
    rw [Nat.cast_succ,← add_assoc]
    exact (ih (by omega)).trans (.one (step _) (inside _ (by omega) (by omega))
      (inside _ (by omega) (by omega)))

namespace Face
variable (f : Face) (t u v : ℤ)

def normal (f : Face) := if f.pos then unit f.axis else -unit f.axis

theorem level_next :
    f.atLevel (t+1) u v = f.atLevel t u v + f.normal := by
  funext i
  rcases f.axes i with rfl|rfl|rfl <;>
    cases hp : f.pos <;> simp [normal,sign,unit,hp,f.ab.symm,f.ac.symm]
  omega

theorem lane_next : f.atLevel t (u+1) v = f.atLevel t u v + unit f.b := by
  funext i
  rcases f.axes i with rfl|rfl|rfl <;> simp [unit,f.ab,f.bc.symm]

theorem cross_next : f.atLevel t u (v+1) = f.atLevel t u v + unit f.c := by
  funext i
  rcases f.axes i with rfl|rfl|rfl <;> simp [unit,f.ac,f.bc]

theorem step_level : Step (f.atLevel t u v) (f.atLevel (t+1) u v) := by
  rw [level_next,normal]
  split
  · exact step_unit _ _
  simpa using (step_unit (f.atLevel t u v + -unit f.axis) f.axis).symm

theorem step_lane : Step (f.atLevel t u v) (f.atLevel t (u+1) v) := by
  rw [lane_next]
  exact step_unit _ _

theorem step_cross : Step (f.atLevel t u v) (f.atLevel t u (v+1)) := by
  rw [cross_next]
  exact step_unit _ _

theorem diagonal :
    Step (f.atLevel (t+1) u v) (f.atLevel t u (v+1)) ∨
    Step (f.atLevel t u v) (f.atLevel (t+1) u (v+1)) := by
  by_cases h : f.pos = true
  · left
    rw [level_next,cross_next,normal,ite_eq_left h]
    exact step_switch _ f.ac
  right
  rw [cross_next,level_next,normal,ite_eq_right h]
  simpa using step_switch (f.atLevel t u v + -unit f.axis) f.ac

def ray (f : Face) (t u v : ℤ) : Track := fun i => f.atLevel (t+i) u v

theorem rail : Rail (f.ray t u v) := by
  constructor
  · intro i j h
    have e := congrArg f.height h
    simp [ray] at e
    exact e
  · intro i
    simp only [ray,Nat.cast_succ,← add_assoc]
    exact step_level ..
  · exact ⟨f.normal,fun i => by simp only [ray,Nat.cast_succ,← add_assoc,level_next]⟩

def strip (f : Face) (t u v : ℤ) : Set Cell :=
  Set.range (f.ray t u v) ∪ Set.range (f.ray t u (v+1))

theorem stretch {n : ℕ} (h : 0 < n) :
    Wire (f.strip t u v) (f.atLevel t u v) (f.atLevel t u (v+1)) n 3 := by
  have apart (i j : ℕ) : f.ray t u v i ≠ f.ray t u (v+1) j := by
    intro eq
    have := congrFun eq f.c
    simp [ray] at this
  have a := ladder (f.rail t u v) (f.rail t u (v+1)) apart
    (fun i => f.step_cross (t+i) u v)
    (fun i => by simp only [ray,Nat.cast_succ,← add_assoc]; exact f.diagonal _ _ _) n h
  simpa only [strip,ray,Nat.cast_zero,add_zero] using a

end Face
end HP3D.Grid
