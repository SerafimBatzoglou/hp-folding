module

public import HP3D.SixSubrows

/-! A nonempty row read in increasing X. Index every intervening stretch by its source, the last column of the run on its left. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns

inductive Line where
  | last (c : Chunk)
  | cons (c : Chunk) (w : Gaps) (s : Line)

namespace Line

def first : Line → Chunk
  | .last c | .cons c _ _ => c

def final : Line → Chunk
  | .last c => c
  | .cons _ _ s => s.final

def chunks : Line → List Chunk
  | .last c => [c]
  | .cons c _ s => c :: s.chunks

def word : Line → Gaps
  | .last c => solid c.m
  | .cons c w s => solid c.m ++ w ++ s.word

def len : Line → ℕ
  | .last c => c.n
  | .cons c _ s => c.n+s.len

def cost : Line → ℕ
  | .last c => c.m-1
  | .cons c w s => (c.m-1)+(30+10*w.length)+s.cost

noncomputable def kept (x z : ℤ) : Line → Finset Site
  | .last c => c.sites x z
  | .cons c _ s => c.sites x z ∪ kept (x+c.n) z s

def price (x : ℤ) (fee : ℤ → ℕ) : Line → ℕ
  | .last _ => 0
  | .cons c w s => (w.length - positives w + fee (x+c.n-1)) + price (x+c.n) fee s

def ForEach (P : ℤ → Chunk → Gaps → Chunk → Prop) (x : ℤ) : Line → Prop
  | .last _ => True
  | .cons c w s => P (x+c.n-1) c w s.first ∧ ForEach P (x+c.n) s

def Source (s : Line) (x u : ℤ) : Prop :=
  ¬ ForEach (fun a _ _ _ => a ≠ u) x s

theorem length (s : Line) : s.len = tally Chunk.n s.chunks := by
  induction s with
  | last c => simp [len,tally,chunks]
  | cons c w s ih => rw [len,chunks,tally_cons,ih]

theorem wide (s : Line) : 2 ≤ s.len := by
  cases s with
  | last c => exact c.wide
  | cons c w s => exact c.wide.trans (Nat.le_add_right ..)

theorem cheap (s : Line) : s.cost ≤ 16*s.word.length := by
  induction s with
  | last c => simp [cost,word,solid]; omega
  | cons c w s ih =>
    have := c.large
    simp only [cost,word,solid,List.length_append,List.length_replicate]
    omega

theorem ready (s : Line) (h : ∃ f, Planned s.chunks f) (x : ℤ) :
    ForEach (fun _ a _ b => Facing a b) x s := by
  induction s generalizing x with
  | last c => trivial
  | cons c w s ih =>
    obtain ⟨f,d⟩ := h
    rw [chunks] at d
    refine ⟨?_,ih ⟨_,d.tail⟩ _⟩
    cases s <;> exact d.1

theorem source_cons (c : Chunk) (w : Gaps) (s : Line) (x u : ℤ) :
    (cons c w s).Source x u ↔ x+c.n-1=u ∨ s.Source (x+c.n) u := by
  simp only [Source,ForEach,ne_eq]
  tauto

theorem within {s : Line} {x u : ℤ} (h : s.Source x u) :
    x < u ∧ u+2 < x+s.len := by
  induction s generalizing x with
  | last c => exact (h trivial).elim
  | cons c w s ih =>
    have := c.wide
    have := s.wide
    rw [len]
    rcases (source_cons ..).mp h with e|e
    · omega
    have := ih e
    omega

end Line

end Tiles

end HP3D.Profile.Runs
