module

public import HP3D.DepthTangent

/-! Read counts at arbitrary heights directly from the list of occupied intervals. Recover the number of upper cuts and high sites. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


def Post.has (i : ℕ) (p : Post) := decide (p.lo ≤ i ∧ i < p.hi)
def Posts.layer (l : List Post) (i : ℕ) := l.countP (Post.has i)

theorem Posts.layer_seq (p : ℕ → Post) (n i : ℕ) :
    layer (seq p n) i = ∑ a ∈ range n, if (p a).lo ≤ i ∧ i < (p a).hi then 1 else 0 := by
  induction n generalizing p with
  | zero => simp [seq,layer]
  | succ n ih =>
    rw [step,sum_range_succ',← ih (fun i => p (i+1))]
    simp [layer,Post.has,List.countP_cons]

variable {w : Choice} {k m : ℕ}

theorem Valid.shallow (h : Valid w k m) (i : ℕ) : w.low i ≤ k-1 := by
  have := h.depth
  have := h.holes
  unfold Choice.low
  split_ifs <;> omega

theorem Valid.roof (h : Valid w k m) (i : ℕ) (a : i < w.n) :
    (if w.low i ≤ k-1 ∧ k-1 < w.high k i then 1 else 0) + w.shortened i = 1 ∧
    (if w.low i ≤ k ∧ k < w.high k i then 1 else 0) = w.raised i := by
  have := h.shallow i
  have := h.rise
  have := h.depth
  have := h.bit
  have := h.alone
  unfold Choice.shortened Choice.raised Choice.high
  split_ifs <;> omega

namespace Block
variable (b : Block k)

theorem cuts : Posts.layer b.posts (k-1)+b.q=b.n := by
  rw [posts,Posts.layer_seq,← b.ok.count_cut,← sum_add_distrib]
  exact (sum_congr rfl fun i e => (b.ok.roof i (mem_range.mp e)).1).trans (by simp)

theorem high : Posts.layer b.posts k=b.a+b.c := by
  rw [posts,Posts.layer_seq,← b.ok.count_high]
  exact sum_congr rfl fun i e => (b.ok.roof i (mem_range.mp e)).2

theorem missing {j : ℕ} (e : j < k-1) :
    Posts.layer b.posts j + (∑ i ∈ range b.n, if j < b.toChoice.low i then 1 else 0)=b.n := by
  rw [posts,Posts.layer_seq,← sum_add_distrib]
  apply Eq.trans _ (show (∑ _i ∈ range b.n, (1:ℕ))=b.n by simp)
  refine sum_congr rfl fun i f => ?_
  have := (b.ok.bounds i (mem_range.mp f)).1
  unfold Block.post
  dsimp
  split_ifs <;> omega

end Block

end HP3D.Profile.Runs.Depth
