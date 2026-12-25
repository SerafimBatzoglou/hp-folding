module

public import HP3D.DepthOccupy

/-! A lower bound on genuine in-row contacts. Deduct all consecutive H pairs, using only the bond credit on the connectors. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


variable {k : ℕ}

def Block.net (b : Block k) : ℤ := 2*(b.count:ℤ)+1-2*b.n-b.charge

namespace Row

def posts (s : Row k) := s.blocks.flatMap Block.posts

theorem size (s : Row k) : s.posts.length=s.len := by
  induction s with
  | last b => simp [posts,blocks,len,Block.size]
  | cons b w a s ih =>
    change (b.posts++s.posts).length=_
    rw [List.length_append,ih,Block.size,len]

theorem legal (s : Row k) : Posts.Valid k s.posts := by
  intro p h
  obtain ⟨b,_,g⟩ := List.mem_flatMap.mp h
  exact b.legal p g

theorem footprint (s : Row k) (x z : ℤ) : Posts.occupy x z s.posts=s.sites x z := by
  induction s generalizing x with
  | last b => simp [posts,blocks,sites,Block.occupy]
  | cons b w a s ih =>
    change Posts.occupy x z (b.posts++s.posts)=_
    rw [Posts.join,Block.occupy,Block.size,ih,sites]

theorem covered (s : Row k) :
    (s.blocks.map Block.net).sum+(((s.blocks.map (fun b => b.count-1)).sum:ℕ):ℤ) ≤
    Posts.value k s.posts := by
  induction s with
  | last b =>
    have := b.pays
    have := b.lengths
    simp [posts,blocks,Block.net]
    omega
  | cons b w a s ih =>
    change _ ≤ Posts.value k (b.posts++s.posts)
    refine le_trans ?_ (Posts.append s.legal b.posts)
    have := b.pays
    have := b.lengths
    rw [blocks,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.cast_add]
    unfold Block.net at *
    omega

theorem within (s : Row k) (x z : ℤ) :
    2*((s.blocks.map Block.net).sum+s.word.length) ≤
      (volume (s.sites x z):ℤ) + 2*(s.paid+(positives s.word:ℤ)) + 4*(k+1:ℤ) := by
  have a := Posts.account s.legal x z
  rw [s.footprint] at a
  have := s.covered
  have := s.debit
  omega

end Row

end HP3D.Profile.Runs.Depth
