module

public import CubicHP.TrackPocket

/-! Attach the three-site pocket to the same entrance as the
stretched cube and the same reset as the paired turns. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

def notchFront (u : ℕ) :=
  Double.join (ramp u) u (Double.join (fun _ => (0,1,0)) (u+1) (fun _ => (0,2,0)))

def notch (u c d : ℕ) :=
  Double.join (notchFront u) (u+2) (Double.join (pocket u c d) (d-1) (capLine d))

def Rim (p : Site) :=
  X p = 0 ∧ (0 ≤ Y p ∧ Y p ≤ 1 ∧ Z p ≤ 0 ∨ Y p = 2 ∧ Z p = 0)

namespace Notch
variable {u c d : ℕ} (v : Notch u c d)
include v

theorem front : Arc (notchFront u) 0 (u+2) (0,0,0) (0,2,0) Rim := by
  have p := (Arc.one (u+1) (0,1,0)).chain (Arc.one (u+2) (0,2,0)) rfl (by decide)
    (by intro r a b; rw [a] at b; revert b; decide)
  have a := (ramp_arc v.room v.even).chain p rfl (by decide) (by
    intro r a b; rcases b with rfl|rfl <;> simp [X,Y,Z] at a)
  apply a.region
  intro r b
  rcases b with h|rfl|rfl
  · unfold Rim; omega
  all_goals unfold Rim; decide

theorem arc : Arc (notch u c d) 0 (d+2) (0,0,0) (2,2,0)
    (fun p => Rim p ∨ UnderCorner p ∨ p = ((1,1,0) : Site) ∨
      p = ((1,2,0) : Site) ∨ p = ((2,2,0) : Site)) := by
  have := v.tail
  have t := v.pocket_arc.1.chain (cap_arc d) (by omega) (by decide) (by
    intro p a b
    have := a.2
    rcases b with rfl|rfl|rfl <;> contradiction)
  apply v.front.chain t rfl (by decide)
  intro p a b
  unfold Rim at a
  rcases b with h|rfl|rfl|rfl
  · unfold UnderCorner at h; omega
  all_goals simp [X] at a

theorem zone (free : Bool) {i : ℕ} (l : i < d+2) : Slab 2 free (notch u c d i) := by
  have m : notch u c d i ≠ ((2,2,0) : Site) := fun e =>
    l.ne (v.arc.run.simple _ l.le _ le_rfl (e.trans v.arc.stop.symm))
  have p := v.arc.mem i (Nat.zero_le _) l.le
  generalize notch u c d i = q at m p ⊢
  rcases p with a|b|rfl|rfl|rfl
  · unfold Rim at a
    exact ⟨by omega,by omega,by omega,.inl (by omega)⟩
  · unfold UnderCorner at b
    exact ⟨by omega,by omega,by omega,.inl (by omega)⟩
  · exact ⟨by decide,by decide,by decide,.inl (by decide)⟩
  · exact ⟨by decide,by decide,by decide,.inl (by decide)⟩
  contradiction

theorem sites :
    let f := notch u c d
    f 0 = (0,0,0) ∧ f u = (0,1,-1) ∧ f (u+1) = (0,1,0) ∧ f (u+2) = (0,2,0) ∧
    f (u+3) = (0,2,-1) ∧ f c = (1,2,-1) ∧ f (d-1) = (1,1,-1) ∧
    f d = (1,1,0) ∧ f (d+1) = (1,2,0) := by
  have := v.gap
  have := v.tail
  refine ⟨v.arc.start,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [notch,Double.join_left _ _ (by omega),notchFront,Double.join_left _ _ le_rfl]
    exact (ramp_arc v.room v.even).stop
  · rw [notch,Double.join_left _ _ (by omega),notchFront,Double.join_right _ _ (by omega),
        Double.join_left _ _ le_rfl]
  · rw [notch,Double.join_left _ _ le_rfl]; exact v.front.stop
  · rw [notch,Double.join_right _ _ (by omega),Double.join_left _ _ (by omega)]
    exact v.pocket_arc.1.start
  · rw [notch,Double.join_right _ _ (by omega),Double.join_left _ _ (by omega)]
    exact v.pocket_arc.2
  · rw [notch,Double.join_right _ _ (by omega),Double.join_left _ _ le_rfl]
    exact v.pocket_arc.1.stop
  · rw [notch,Double.join_right _ _ (by omega),Double.join_right _ _ (by omega)]
    exact (cap_arc d).start
  rw [notch,Double.join_right _ _ (by omega),Double.join_right _ _ (by omega),
    capLine,Double.join_right _ _ (by omega),Double.join_left _ _ le_rfl]

end Notch
end CubicHP.Ratio.Slide.Board
