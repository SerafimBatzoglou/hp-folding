module

public import HP3D.TileBar

/-! End depths, top cuts and marks for each run of at least three H beads on a straight row. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

structure Chunk where
  m : ℕ
  large : 3 ≤ m
  mark : Option Bool
  special : mark ≠ none → m=3

namespace Chunk
variable (c : Chunk)

def n := width c.m
def cutL := decide (c.m < 3*c.n)
def cutR := decide (c.m+1 < 3*c.n)
def markL := decide (c.mark = some false)
def markR := decide (c.mark = some true)
def hole := decide (c.m=3 ∧ c.mark = none)
def l := 3-c.cutL.toNat-c.markL.toNat
def r := 3-c.cutR.toNat-c.markR.toNat
def first : ℤ := c.l - (1:ℤ)
def last : ℤ := c.r - (1:ℤ)

theorem size : c.n=(c.m+2)/3 + if c.m=3 then 1 else 0 :=
  ite_eq_left c.large

theorem wide : 2 ≤ c.n := by
  have := c.large
  rw [size]; split <;> omega

theorem counts : c.cutL.toNat+c.cutR.toNat = Field.cuts.value c.m := by
  have := c.large
  have val (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl
  simp only [Field.value,inRun,ite_eq_left c.large,cutL,cutR,n,width,columns,
    val,decide_eq_true_eq]
  split_ifs <;> omega

theorem depths : 1 ≤ c.l ∧ c.l ≤ 3 ∧ 1 ≤ c.r ∧ c.r ≤ 3 := by
  have := Returns.bit c.cutL
  have := Returns.bit c.cutR
  have := Returns.bit c.markL
  have := Returns.bit c.markR
  unfold l r
  omega

theorem normal : 0 ≤ c.first ∧ c.first ≤ 2 ∧ 0 ≤ c.last ∧ c.last ≤ 2 := by
  have := c.depths
  unfold first last
  omega

theorem count : c.l + (c.n-2)*3 + c.r = c.m + c.hole.toNat := by
  have := c.wide
  have h := c.large
  have u := c.counts
  have v := c.special
  simp only [Field.value,inRun,ite_eq_left h,← show c.n = columns c.m from ite_eq_left h] at u
  have := Returns.bit c.cutL
  have := Returns.bit c.cutR
  have y : c.markL.toNat + c.markR.toNat + c.hole.toNat = if c.m=3 then 1 else 0 := by
    cases e : c.mark with
    | none => by_cases z : c.m=3 <;> simp [markL,markR,hole,z,e]
    | some f =>
      have z := v (by simp [e])
      cases f <;> simp [markL,markR,hole,z,e]
  have b := c.size
  unfold l r
  split_ifs at * <;> omega

theorem high : c.n > 2 → 2 ≤ c.r := by
  intro h
  have m : c.m ≠ 3 := by have := c.size; intro q; rw [q] at this; simp at this; omega
  have z : c.mark = none := by by_contra t; exact m (c.special t)
  have := Returns.bit c.cutR
  simp [r,markR,z]
  omega

end Chunk

end Tiles

end HP3D.Profile.Runs
