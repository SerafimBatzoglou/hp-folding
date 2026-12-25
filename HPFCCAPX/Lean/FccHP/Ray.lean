module

public import FccHP.Axis

/-! An intrinsic test for a strip in either direction from a marker.
Use the ordered pair (outward normal, forward step). Reversing both
gives the other strip. -/
@[expose] public section
namespace FccHP

variable {w : Word} {f : Fold w} {C d v p q e s a b : Site} {U W V : ℤ}

theorem Frame.negate (h : Frame d v p q) : Frame (-d) (-v) (-p) (-q) := by
  have z := h.invert.rev
  rwa [show -d-(p-d) = -p by abel,show -d-(q-d) = -q by abel] at z

theorem Frame.same_normal (h : Frame d v p q) (g : Frame d s a b) :
    a = p ∨ a = p-v ∨ a = q ∨ a = q-v := by
  have u := (g.between 0).1
  have r := (h.pairs 0).cases u
  simpa only [zero_add] using r

namespace Fold

structure Ray (f : Fold w) (C d v p : Site) (W : ℤ) : Prop where
  long : 2 < W
  profile : ∀ r, 1 ≤ r → r ≤ W → ∀ j : ℤ, -r ≤ j → j ≤ r →
    f.Exit d (C+r • p+j • v) ∧
    (f.Interior (C+r • p+j • v-d) ↔ r = W) ∧
    (r < W → C+r • p+j • v-d-d ∉ f.black)

namespace Ray
variable (h : f.Ray C d v p W)

include h in
theorem probe {y : Site} (e : y = v ∨ y = -v) : C+p+p+y ∈ f.black := by
  have g := h.long
  rcases e with eq|eq <;> subst y
  · have m := (h.profile 2 (by decide) (by omega) 1 (by decide) (by decide)).1.1
    rw [show C+p+p+v = C+(2 : ℤ) • p+(1 : ℤ) • v by abel]
    exact m
  · have m := (h.profile 2 (by decide) (by omega) (-1) (by decide) (by decide)).1.1
    rw [show C+p+p+-v = C+(2 : ℤ) • p+(-1 : ℤ) • v by abel]
    exact m

theorem excluded (frame : Frame d v p q) (op : f.Ray C (-d) (-v) (-p) U) :
    C+q+q-v ∉ f.black := by
  have g := op.long
  have m := (op.profile 2 (by decide) (by omega) (-1) (by decide) (by decide)).2.2 g
  have eq : C+q+q-v = C+(2 : ℤ) • (-p)+(-1 : ℤ) • (-v)- -d- -d := by
    rw [show q = d+v-p by rw [← frame.sum]; abel]
    abel
  rwa [eq]

theorem forward (frame : Frame d v p q) (op : f.Ray C (-d) (-v) (-p) U)
    (other : Frame d s a b) (g : f.Ray C d s a V) (axis : s = v ∨ s = -v) :
    a = p ∨ a = p-v := by
  have no := excluded frame op
  rcases frame.same_normal other with ha|ha|ha|ha
  · exact .inl ha
  · exact .inr ha
  · exfalso
    subst a
    rw [sub_eq_add_neg] at no
    exact no (g.probe (by rcases axis with rfl|rfl <;> simp))
  · exfalso
    subst a
    rw [show C+q+q-v = C+(q-v)+(q-v)+v by abel] at no
    exact no (g.probe (by rcases axis with rfl|rfl <;> simp))

include h in
theorem width_eq (g : f.Ray C d s a V) (dir : a = p ∨ a = p-v) : W = V := by
  let r := min W V
  have r1 : 1 ≤ r := le_min (by have := h.long; omega) (by have := g.long; omega)
  have m := (g.profile r r1 (min_le_right _ _) 0 (by omega) (by omega)).2.1
  rw [zero_zsmul,add_zero] at m
  have n : f.Interior (C+r • a-d) ↔ r = W := by
    rcases dir with e|e
    · have v' := (h.profile r r1 (min_le_left _ _) 0 (by omega) (by omega)).2.1
      rwa [zero_zsmul,add_zero,← e] at v'
    · rw [e,zsmul_sub,show C+(r • p-r • v) = C+r • p+(-r) • v by rw [neg_zsmul]; abel]
      exact (h.profile r r1 (min_le_left _ _) (-r) (by omega) (by omega)).2.1
  have eq := m.symm.trans n
  unfold r at eq
  omega

end Ray
end Fold
end FccHP
