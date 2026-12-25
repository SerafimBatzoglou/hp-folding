module

public import CubicHP.TrackNotchTime

/-! End of the direct turns. A staircase may move the second contact
far along the word. The following arch can shrink to a single step. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

def directEnd (n : ℕ) :=
  Double.join (fun _ => (1,2,-1)) (n-2)
    (Double.join (fun _ => (1,2,0)) (n-1) (fun _ => (2,2,0)))

def directExit (d t n : ℕ) : Line :=
  if n = d+4 then lastThree n
  else via (zig 0 2 0 (-1) (d+2) t) t (arch 0 2 1 2 (-2) (t+1) (n-2-1)) (n-2)
    (directEnd n)

def ExitSpace (p : Site) :=
  (2 ≤ Y p ∧ 2 ≤ X p + Y p ∧ X p + Y p ≤ 3 ∧ Z p ≤ 0) ∨ p = diag 2

structure Direct (u d t n : ℕ) : Prop where
  first : 2 ≤ u
  even : u%2 = 0
  pin : d = u+2
  long : d+4 ≤ n
  endEven : n%2 = 0
  detour : n ≠ d+4 → d+3 ≤ t ∧ t+3 ≤ n ∧ t%2 = 1

namespace Direct
variable {u d t n : ℕ} (v : Direct u d t n)
include v

theorem middle : d%2 = 0 := by have := v.even; have := v.pin; omega

theorem exit_arc : Arc (directExit d t n) (d+2) n (0,2,0) (2,2,0) ExitSpace := by
  have := v.long
  have := v.middle
  have := v.endEven
  unfold directExit
  split <;> rename_i k
  · rw [show d+2 = n-2 by omega]
    apply (last_three_arc (by omega : 2 ≤ n)).region
    intro p a
    rcases a with rfl|rfl|rfl <;> unfold ExitSpace <;> decide
  obtain ⟨l,r,e⟩ := v.detour k
  have a := (Arc.one (n-1) (1,2,0)).chain (Arc.one n (2,2,0)) (by omega) (by decide)
    (by intro p x y; rw [x] at y; revert y; decide)
  have b := (Arc.one (n-2) (1,2,-1)).chain a (by omega) (by decide)
    (by intro p x y; rw [x] at y; revert y; decide)
  have z := zig_arc 0 2 0 (-1) (a := d+2) (b := t) (by omega) (by omega) (by decide)
  have f (m : t+1 < n-2) :=
    arch_arc 0 2 1 2 (-2) (a := t+1) (b := n-2-1) (by omega) (by omega) (by decide)
  have g := z.via b (by omega) f (by decide) (by decide) (by decide)
    (by intro p x y; unfold Steps at x; unfold Columns at y; omega)
    (by intro p x y; rcases y with rfl|rfl|rfl <;> simp [Steps,X] at x)
    (by intro p x y; rcases y with rfl|rfl|rfl <;> simp [Columns,X,Y,Z] at x)
  apply g.region
  intro p x
  rcases x with y|y|rfl|rfl|rfl
  · unfold Steps at y; left; omega
  · unfold Columns at y; left; omega
  all_goals unfold ExitSpace; decide

theorem late : directExit d t n (n-1) = (1,2,0) := by
  have := v.long
  unfold directExit
  split <;> rename_i k
  · rw [lastThree,Double.join_right _ _ (by omega),Double.join_left _ _ le_rfl]
  have := v.detour k
  rw [via_right (by omega) (by omega),directEnd,
    Double.join_right _ _ (by omega),Double.join_left _ _ le_rfl]

theorem inset (l : d+3 ≤ t) (r : t+3 ≤ n) : directExit d t n t = (0,2,-1) := by
  have k : n ≠ d+4 := by omega
  have := v.detour k
  have := v.middle
  rw [directExit,ite_eq_right k,via_left le_rfl]
  exact (zig_arc 0 2 0 (-1) (a := d+2) (b := t) (by omega) (by omega) (by decide)).stop

end Direct
end CubicHP.Ratio.Slide.Board
