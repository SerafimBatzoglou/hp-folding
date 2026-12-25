module

public import HP3D.DepthRegular

/-! Expose the word of post intervals before making any cuts. Each run has at most 41 deviations at each height relative to full columns. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

open Posts

def emit (j m : ℕ) := ((pick j m).toList.flatMap Block.posts)
def stream (j : ℕ) (a : Gaps) := (sequenceOf j a).flatMap Block.posts

theorem flat (j : ℕ) (l : List ℕ) :
    (l.filterMap (pick j)).flatMap Block.posts=l.flatMap (emit j) := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    cases e : pick j m <;> simp [emit,e,ih]

theorem stream_eq (j : ℕ) (a : Gaps) : stream j a=(sizes 1 a).flatMap (emit j) :=
  flat j _

theorem width_close (j m : ℕ) :
    (emit j m).length*(key j).k ≤ m+1024 ∧ m ≤ (emit j m).length*(key j).k+1024 ∧
      (emit j m).length ≤ m := by
  have g := spec j m
  have := (Key.data (member j)).2.1
  cases e : pick j m with
  | none =>
    rw [e,CoversPrice] at g
    simp [emit,e,g.2]
  | some b =>
    rw [e,CoversPrice] at g
    simp only [emit,e,Option.toList_some,List.flatMap_singleton,b.size]
    have := b.close
    have := b.lengths
    omega

theorem emits (j m : ℕ) : Posts.Valid (key j).k (emit j m) := by
  cases e : pick j m with
  | none => simp [emit,e,Posts.Valid]
  | some b => simpa [emit,e] using b.legal

theorem almost (j m i : ℕ) (d : i < (key j).k) :
    (emit j m).length ≤ layer (emit j m) i + 40 := by
  cases e : pick j m with
  | none => simp [emit,e]
  | some b =>
    simp only [emit,e,Option.toList_some,List.flatMap_singleton,b.size]
    have := (Key.data (member j)).2.1
    by_cases h : i=(key j).k-1
    · subst i
      have := b.cuts
      have := b.close
      have := b.few
      omega
    have := b.below (j:=i) (by omega)
    omega

theorem few (j m i : ℕ) (d : (key j).k ≤ i) : layer (emit j m) i ≤ 41 := by
  cases e : pick j m with
  | none => simp [emit,e,layer]
  | some b =>
    simp only [emit,e,Option.toList_some,List.flatMap_singleton]
    by_cases h : i=(key j).k
    · subst i
      have := b.high
      have := b.few
      have := b.close
      have := b.ok.bit
      have := (Key.data (member j)).2.1
      omega
    have z : layer b.posts i=0 := by
      rw [layer,List.countP_eq_zero]
      intro p a
      have := (b.legal p a).2.2
      simp [Post.has]
      omega
    omega

end

end HP3D.Profile.Runs.Depth
