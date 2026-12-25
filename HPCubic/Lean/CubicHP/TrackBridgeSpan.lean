module

public import CubicHP.TrackHigherTime

/-! Before a short reset there are two ways to reach (1,2,-1),
using a staircase or an arch. Their endpoints have the same clocks. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

def spanWalk (stairs : Bool) (t u : ℕ) : Line :=
  if stairs then Double.join (zig 0 2 0 (-1) (t+1) (u-1)) (u-1) (fun _ => (1,2,-1))
  else Double.join (fun _ => (0,2,0)) (t+1) (arch 0 2 1 2 (-1) (t+2) u)

def SpanSpace (p : Site) :=
  2 ≤ Y p ∧ 2 ≤ X p+Y p ∧ X p+Y p ≤ 3 ∧ Z p ≤ 0 ∧ (X p ≤ 0 ∨ Z p < 0)

variable {t u : ℕ}

theorem span_arc (stairs : Bool) (g : t+3 ≤ u) (o : t%2 = 1) (e : u%2 = 0) :
    Arc (spanWalk stairs t u) (t+1) u (0,2,0) (1,2,-1) SpanSpace := by
  unfold spanWalk
  split
  · have a := zig_arc 0 2 0 (-1) (a := t+1) (b := u-1) (by omega) (by omega) (by decide)
    have b := a.chain (Arc.one u (1,2,-1)) (by omega) (by decide)
      (by intro p x y; rw [y] at x; revert x; unfold Steps; decide)
    apply b.region
    intro p x
    unfold SpanSpace
    rcases x with h|rfl
    · unfold Steps at h; omega
    decide
  have a := arch_arc 0 2 1 2 (-1) (a := t+2) (b := u) (by omega) (by omega) (by decide)
  have b := (Arc.one (t+1) (0,2,0)).chain a rfl (by decide)
    (by intro p x y; rw [x] at y; revert y; unfold Columns; decide)
  apply b.region
  intro p x
  unfold SpanSpace
  rcases x with rfl|h
  · decide
  unfold Columns at h; omega

def shortFront (stairs : Bool) (t u : ℕ) :=
  Double.join (arch 0 0 0 1 0 0 t) t (spanWalk stairs t u)

def shortBridge (stairs : Bool) (t u : ℕ) :=
  Double.join (shortFront stairs t u) u
    (Double.join (fun _ => (1,1,-1)) (u+1) (capLine (u+2)))

structure ShortBridge (t u : ℕ) : Prop where
  pre : 3 ≤ t
  odd : t%2 = 1
  gap : t+3 ≤ u
  even : u%2 = 0

namespace ShortBridge
variable (v : ShortBridge t u) (stairs : Bool)
include v

theorem front : Arc (shortFront stairs t u) 0 u (0,0,0) (1,2,-1)
    (fun p => Columns 0 0 0 1 0 p ∨ SpanSpace p) := by
  have := v.pre
  have := v.odd
  apply (arch_arc 0 0 0 1 0 (a := 0) (b := t) (by omega) (by omega) (by decide)).chain
    (span_arc stairs v.gap v.odd v.even) rfl (by decide)
  intro p x y
  unfold Columns at x; unfold SpanSpace at y; omega

theorem arc : Arc (shortBridge stairs t u) 0 (u+2+2) (0,0,0) (2,2,0)
    (fun p => (Columns 0 0 0 1 0 p ∨ SpanSpace p) ∨ p = ((1,1,-1) : Site) ∨
      p = ((1,1,0) : Site) ∨ p = ((1,2,0) : Site) ∨ p = diag 2) := by
  have a := (Arc.one (u+1) (1,1,-1)).chain (cap_arc (u+2)) rfl (by decide)
    (by intro p x y; rw [x] at y; revert y; decide)
  apply (v.front stairs).chain a rfl (by decide)
  intro p x y
  rcases y with rfl|rfl|rfl|rfl <;> revert x <;> unfold Columns SpanSpace <;> decide

theorem zone (free : Bool) {i : ℕ} (l : i < u+2+2) :
    Slab 2 free (shortBridge stairs t u i) := by
  have a := v.arc stairs
  have m : shortBridge stairs t u i ≠ diag 2 := fun e =>
    l.ne (a.run.simple _ l.le _ le_rfl (e.trans a.stop.symm))
  have p := a.mem i (Nat.zero_le _) l.le
  generalize shortBridge stairs t u i = q at m p ⊢
  rcases p with (h|h)|rfl|rfl|rfl|rfl
  · unfold Columns at h; exact ⟨by omega,by omega,by omega,.inl (by omega)⟩
  · unfold SpanSpace at h; exact ⟨by omega,by omega,by omega,.inl (by omega)⟩
  · exact ⟨by decide,by decide,by decide,.inl (by decide)⟩
  · exact ⟨by decide,by decide,by decide,.inl (by decide)⟩
  · exact ⟨by decide,by decide,by decide,.inl (by decide)⟩
  contradiction

end ShortBridge
end CubicHP.Ratio.Slide.Board
