module

public import HP3D.LongClimb

/-! Check all five guarded footprints. Each ascent can meet the remaining path only at its prescribed endpoint. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Long
open Grid Lower FccHP Tube

namespace Style

theorem region_ok (c : Style) {w : Cell} (h : w ∈ c.region) :
    (w 0=0 ∨ w 0=1) ∧ c.high ≤ w 1 ∧
    -c.route.backwardReach ≤ w 2 ∧ w 2 ≤ c.route.forwardReach ∧
    (w 2 ≠ 0 → 3 ≤ w 1) := by
  match c with
  | .down | .up | .center | .double false | .double true =>
    simp only [region,Face.flank,Face.top,bay,frame,Set.mem_insert_iff,Set.mem_union,
      tunnel,Set.mem_ofPred] at h
    repeat' (rcases h with h|h)
    all_goals simp [port,dock,high,Face.rise,Face.head,Face.sign,y,z,
      route,Route.backwardReach,Route.forwardReach] at *
    all_goals omega

theorem only_dock (c : Style) {x p : ℤ} {w : Cell} (a : w ∈ c.line x p) (b : w ∈ c.region) :
    w = c.dock x := by
  have eq := le_antisymm a.2.2.1 (c.region_ok b).2.1
  refine Face.coords _ _ _ _ a.1 eq ?_
  rw [a.2.2.2,eq,offset]
  by_cases e : c = .center
  · subst c; rfl
  simp [e]

def rangeOf (c : Style) (p q : ℤ) := Face.Allowed p q c.route.backwardReach c.route.forwardReach

theorem line_ok (c : Style) {x p q a : ℤ} {w : Cell} (h : w ∈ c.line x a)
    (e : x=0 ∧ a=p ∨ x=1 ∧ a=q) : w ∈ c.rangeOf p q := by
  have d : 0 ≤ c.route.backwardReach ∧ 0 ≤ c.route.forwardReach := by
    match c with
    | .down | .up | .center | .double false | .double true => decide
  obtain ⟨l,g,_,z⟩ := h
  rw [offset] at z
  simp only [rangeOf,Face.Allowed,Set.mem_ofPred]
  split at z
  · rename_i r
    rw [r.1]
    simp [route,Route.backwardReach,Route.forwardReach]
    omega
  omega

theorem confined (c : Style) {p q : ℤ} (a : p ≤ 2) (b : q ≤ 2) :
    c.line 0 p ∪ c.region ∪ c.line 1 q ⊆ c.rangeOf p q := by
  rintro w ((h|h)|h)
  · exact c.line_ok h (.inl ⟨rfl,rfl⟩)
  · obtain ⟨u,g,l,r,t⟩ := c.region_ok h
    have := c.levels
    exact ⟨u,l,r,by intros; constructor <;> intros <;> omega,t⟩
  exact c.line_ok h (.inr ⟨rfl,rfl⟩)

end Style

end Long

end HP3D.Profile.Runs.Returns
