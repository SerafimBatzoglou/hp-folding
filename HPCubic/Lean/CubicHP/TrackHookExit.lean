module

public import CubicHP.TrackDirectTime

/-! Run the previously proved ground hook backwards from the first
edited pin. Its farthest site still has diagonal sum at most three. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave Single

def hookFloor (d n i : ℕ) := hook ((n-d-4)/2) (n-2-i)

def hookExit (d n : ℕ) :=
  Double.join (hookFloor d n) (n-2)
    (Double.join (fun _ => (1,2,0)) (n-1) (fun _ => (2,2,0)))

def OnFloor (p : Site) :=
  X p ≤ 1 ∧ 1 ≤ Y p ∧ 0 ≤ X p+Y p ∧ X p+Y p ≤ 3 ∧ Z p = 0

def FloorSpace (p : Site) := OnFloor p ∨ p = diag 2

variable {d n : ℕ} (l : d+4 ≤ n) (e : (n-d)%2 = 0)
include l e

theorem hook_floor_arc : Arc (hookFloor d n) d (n-2) (1,1,0) (0,2,0)
    (fun p => OnFloor p ∧ X p+Y p < 3 ∨ X p ≤ 0 ∧ OnFloor p) := by
  have m : 2*((n-d-4)/2)+2 = n-2-d := by omega
  refine ⟨⟨by omega,?_,?_,?_⟩,?_,?_⟩
  · intro i a b
    unfold hookFloor hook
    split_ifs <;> simp [OnFloor,X,Y,Z] <;> omega
  · intro i a b
    unfold hookFloor
    apply adj_symm
    have h := hook_step (h := (n-d-4)/2) (j := n-2-(i+1)) (by omega)
    rwa [show n-2-(i+1)+1 = n-2-i by omega] at h
  · intro i a b j c f g
    have := hook_simple (h := (n-d-4)/2) (i := n-2-i) (j := n-2-j) (by omega) (by omega) g
    omega
  · rw [hookFloor,← m,hook_last]
  rw [hookFloor,Nat.sub_self,hook_first]

theorem hook_exit_arc : Arc (hookExit d n) d n (1,1,0) (2,2,0) FloorSpace := by
  have a := (Arc.one (n-1) (1,2,0)).chain (Arc.one n (2,2,0)) (by omega) (by decide)
    (by intro p x y; rw [x] at y; revert y; decide)
  have b := (hook_floor_arc l e).chain a (by omega) (by decide)
    (by intro p x y; rcases y with rfl|rfl <;> simp [OnFloor,X,Y,Z] at x)
  apply b.region
  intro p x
  rcases x with (a|a)|rfl|rfl
  · exact .inl a.1
  · exact .inl a.2
  · left; unfold OnFloor; decide
  exact .inr rfl

theorem hook_exit_next : hookExit d n (d+1) = (0,1,0) := by
  rw [hookExit,Double.join_left _ _ (by omega),hookFloor,
    show n-2-(d+1) = 2*((n-d-4)/2)+1 by omega,hook_corner]

end CubicHP.Ratio.Slide.Board
