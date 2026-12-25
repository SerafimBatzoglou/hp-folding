module

public import HP3D.SixJoint

/-! Straight walking along any coordinate axis for a prescribed number of steps, including zero. Use only the finite segment of the axis. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts
noncomputable section
namespace Pads

variable {s : Set Cell} {a d y : Cell} {n : ℕ}

theorem finite (e : Step 0 d) (v : ray a d n=y) (h : ∀ i ≤ n, ray a d i ∈ s) :
    Wire s a y n 1 :=
  ⟨_,⟨ray_zero ..,v,h,fun i _ => (rail a e).step i⟩,
    fun _ _ _ _ g => (rail a e).inj g,steps_line _ _ d (fun i _ => ray_step a d i)⟩

def segmentX (x u y z : ℤ) : Set Cell := {p |
  min x u ≤ p 0 ∧ p 0 ≤ max x u ∧ p 1=y ∧ p 2=z}

theorem forward (x u y z : ℤ) (e : x ≤ u) :
    Wire (segmentX x u y z) (pt x y z) (pt u y z) (u-x).toNat 1 := by
  apply finite (d:=pt 1 0 0) (by unfold Step Adj; decide)
  · apply extCell <;> simp [ray]; omega
  intro i hi
  simp [segmentX,ray,min_eq_left e,max_eq_right e]
  omega

def lengthX (x u : ℤ) := (u-x).toNat+(x-u).toNat

theorem horizontal (x u y z : ℤ) :
    Wire (segmentX x u y z) (pt x y z) (pt u y z) (lengthX x u) 1 := by
  rcases le_total x u with a|a
  · rw [show lengthX x u=(u-x).toNat by unfold lengthX; omega]
    exact forward _ _ _ _ a
  rw [show lengthX x u=(x-u).toNat by unfold lengthX; omega,
    show segmentX x u y z = segmentX u x y z by simp [segmentX,min_comm,max_comm]]
  exact Face.flip (forward _ _ _ _ a)

def post (x y z : ℤ) : Set Cell := {p | p 0=x ∧ y ≤ p 1 ∧ p 1 ≤ 2 ∧ p 2=z}

theorem rise (x y z : ℤ) (e : y ≤ 2) :
    Wire (post x y z) (pt x y z) (pt x 2 z) (2-y).toNat 1 := by
  apply finite Face.vertical_dir
  · apply extCell <;> simp [ray]; omega
  intro i hi
  simp [post,ray]
  omega

end Pads
end

end Tiles

end HP3D.Profile.Runs
