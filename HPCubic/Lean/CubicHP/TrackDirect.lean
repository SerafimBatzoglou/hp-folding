module

public import CubicHP.TrackDirectExit

/-! No intermediate arch in the entrance. This keeps the whole
second row free for the exit, including the shared ground corner. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

def directFront (u d : ℕ) :=
  Double.join (ramp u) u (Double.join (fun _ => (1,1,-1)) (d-1)
    (Double.join (fun _ => (1,1,0)) d (fun _ => (0,1,0))))

def directPath (u d t n : ℕ) := Double.join (directFront u d) (d+1) (directExit d t n)

def EntrySpace (p : Site) :=
  0 ≤ X p ∧ X p ≤ Y p ∧ Y p ≤ 1 ∧ Z p ≤ 0

namespace Direct
variable {u d t n : ℕ} (v : Direct u d t n)
include v

theorem front : Arc (directFront u d) 0 (d+1) (0,0,0) (0,1,0) EntrySpace := by
  have := v.pin
  have a := (Arc.one d (1,1,0)).chain (Arc.one (d+1) (0,1,0)) rfl (by decide)
    (by intro p x y; rw [x] at y; revert y; decide)
  have b := (Arc.one (d-1) (1,1,-1)).chain a (by omega) (by decide)
    (by intro p x y; rw [x] at y; revert y; decide)
  have f := (ramp_arc v.first v.even).chain b (by omega) (by decide)
    (by intro p x y; rcases y with rfl|rfl|rfl <;> simp [X,Y,Z] at x)
  apply f.region
  intro p x
  rcases x with h|rfl|rfl|rfl
  · unfold EntrySpace; omega
  all_goals unfold EntrySpace; decide

theorem arc : Arc (directPath u d t n) 0 n (0,0,0) (2,2,0)
    (fun p => EntrySpace p ∨ ExitSpace p) := by
  apply v.front.chain v.exit_arc rfl (by decide)
  intro p a b
  unfold EntrySpace at a
  rcases b with h|rfl
  · omega
  simp [diag,X,Y] at a

theorem zone (free : Bool) {i : ℕ} (l : i < n) : Slab 2 free (directPath u d t n i) := by
  have m : directPath u d t n i ≠ diag 2 := fun e =>
    l.ne (v.arc.run.simple _ l.le _ le_rfl (e.trans v.arc.stop.symm))
  have p := v.arc.mem i (Nat.zero_le _) l.le
  generalize directPath u d t n i = q at m p ⊢
  rcases p with a|b|rfl
  · unfold EntrySpace at a
    exact ⟨by omega,by omega,by omega,.inl (by omega)⟩
  · exact ⟨by omega,by omega,by omega,.inl (by omega)⟩
  contradiction

theorem sites :
    let f := directPath u d t n
    f 0 = (0,0,0) ∧ f 1 = (0,0,-1) ∧ f u = (0,1,-1) ∧ f d = (1,1,0) ∧
      f (d+1) = (0,1,0) ∧ f (d+2) = (0,2,0) ∧ f (n-1) = (1,2,0) ∧
      (d+3 ≤ t → t+3 ≤ n → f t = (0,2,-1)) := by
  have := v.first
  have := v.pin
  have := v.long
  refine ⟨v.arc.start,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [directPath,Double.join_left _ _ (by omega),directFront,
       Double.join_left _ _ (by omega),ramp,ite_eq_left (by omega)]; rfl
  · rw [directPath,Double.join_left _ _ (by omega),directFront,
       Double.join_left _ _ le_rfl]
    exact (ramp_arc v.first v.even).stop
  · rw [directPath,Double.join_left _ _ (by omega),directFront,
       Double.join_right _ _ (by omega),Double.join_right _ _ (by omega),
       Double.join_left _ _ le_rfl]
  · rw [directPath,Double.join_left _ _ le_rfl]; exact v.front.stop
  · rw [directPath,Double.join_right _ _ (by omega)]; exact v.exit_arc.start
  · rw [directPath,Double.join_right _ _ (by omega)]; exact v.late
  intro l r
  rw [directPath,Double.join_right _ _ (by omega)]; exact v.inset l r

end Direct
end CubicHP.Ratio.Slide.Board
