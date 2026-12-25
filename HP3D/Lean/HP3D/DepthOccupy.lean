module

public import HP3D.DepthDrops

/-! Identify the list of columns with the exact sites in the certified walk, at every starting position and height. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Posts
variable {x z : ℤ} {a : Site} {l : List Post}

theorem join (l r : List Post) (x z : ℤ) :
    occupy x z (l++r) = occupy x z l ∪ occupy (x+l.length) z r := by
  induction l generalizing x with
  | nil => simp [occupy]
  | cons p l ih =>
    rw [List.cons_append,occupy,ih,occupy,union_assoc,
      show x+1+l.length=x+(p::l).length by simp; omega]

theorem member : a ∈ occupy x z l ↔
    ∃ (i : ℕ) (p : Post), l[i]?=some p ∧ a ∈ p.sites (x+i) z := by
  induction l generalizing x with
  | nil => simp [occupy]
  | cons p l ih =>
    rw [occupy,mem_union,ih]
    constructor
    · rintro (h|⟨i,q,g,h⟩)
      · exact ⟨0,p,rfl,by simpa⟩
      exact ⟨i+1,q,g,by rwa [show x+↑(i+1:ℕ)=x+1+i by omega]⟩
    rintro ⟨_|i,q,g,h⟩
    · simp at g
      subst q
      left
      simpa using h
    right
    exact ⟨i,q,g,by rwa [show x+1+i=x+↑(i+1:ℕ) by omega]⟩

theorem generated {p : ℕ → Post} {n : ℕ} :
    a ∈ occupy x z (seq p n) ↔ ∃ i < n, a ∈ (p i).sites (x+i) z := by
  rw [member]
  constructor
  · rintro ⟨i,q,g,h⟩
    obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp g
    simp [seq] at h l
    exact ⟨i,l,h⟩
  rintro ⟨i,l,h⟩
  refine ⟨i,p i,?_,h⟩
  rw [List.getElem?_eq_getElem (by simpa [seq])]
  simp [seq]

end Posts

namespace Block
variable {k : ℕ} (b : Block k)

theorem size : b.posts.length=b.n := by simp [posts,Posts.seq]

theorem occupy (x z : ℤ) : Posts.occupy x z b.posts=b.sites x z := by
  ext a
  rw [posts,Posts.generated]
  constructor
  · rintro ⟨i,h,g⟩
    obtain ⟨j,d,rfl⟩ := mem_image.mp g
    obtain ⟨u,v⟩ := mem_Ico.mp d
    exact b.mem.mpr ⟨rfl,i,h,rfl,Nat.cast_le.mpr u,Nat.cast_lt.mpr v⟩
  intro h
  obtain ⟨⟨y,i,g,e,u,v⟩,ha⟩ := Returns.Tube.witness (b.placed x z) h
  let t := (cell a 1).toNat
  have r : (t:ℤ) = cell a 1 := by unfold t; omega
  exact ⟨i,g,mem_image.mpr ⟨t,mem_Ico.mpr ⟨by change b.toChoice.low i ≤ t; omega,
    by change t < b.toChoice.high k i; omega⟩,(congrArg site (extCell e.symm r y.symm)).trans ha⟩⟩

end Block

end HP3D.Profile.Runs.Depth
