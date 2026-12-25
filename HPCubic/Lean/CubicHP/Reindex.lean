module

public import CubicHP.ScanFrame

/-! Retain the ordinal of each clipped marker. For a protected turn
advance the first three markers of the second track by three primary
ranks each. This leaves the four-rank spacing across the turn and
takes exactly three early witnesses from the protected double. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan
open Arm Arm.Clip
noncomputable section
open scoped Classical

theorem Frame.distance {p : ℕ → Prop} {t : ℕ → ℕ} {N a b i j : ℕ}
    {xs : Tags} {ds : List ℕ} (f : Frame p t N a b xs ds) (e : i ≤ j) (u : j ≤ xs.length) :
    ordinal ds i + (j-i) ≤ ordinal ds j := by
  induction j, e using Nat.le_induction with
  | base => omega
  | succ j e ih =>
    have := f.strict (show j < j+1 by omega) u
    have := ih (by omega)
    omega

structure Timing where
  limit : ℕ
  blocks : ℕ
  primary : ℕ → Prop
  time : ℕ → ℕ
  raw : Tags
  widths : List ℕ

namespace Timing

def count (c : Timing) := 8*c.blocks
def total (c : Timing) := tally c.primary c.limit
def source (c : Timing) := old c.raw c.blocks
def tags (c : Timing) := clip c.raw c.blocks
def rank (c : Timing) (i : ℕ) := ordinal c.widths (c.source i)
def change (c : Timing) (i : ℕ) :=
  changeTurn c.raw c.blocks ∧ 4*c.blocks ≤ i ∧ i ≤ 4*c.blocks+2
def advance (c : Timing) (i : ℕ) := if c.change i then 3 else 0
def index (c : Timing) (i : ℕ) := c.rank i + c.advance i
def site (c : Timing) (i : ℕ) := primaryAt c.primary c.limit (c.index i)

structure Good (c : Timing) (z : ℕ) : Prop where
  frame : Frame c.primary c.time c.limit 0 c.total c.raw c.widths
  safe : Safe c.raw c.blocks
  order : ∀ {i j}, i < j → j < c.limit → c.time i < c.time j
  parity : ∀ i, c.primary i ↔ c.time i % 2 = z
  bit : z < 2

variable {c : Timing} {z i j : ℕ}

namespace Good
variable (g : c.Good z)
include g

theorem positive : 0 < c.blocks := g.safe.first

theorem size : 8 ≤ c.count := by have := g.positive; unfold count; omega

theorem inside (u : i < c.count) : c.source i ≤ c.raw.length := by
  have := g.safe.inside u
  have := dummy_le c.raw
  unfold source
  omega

theorem true_rank (u : i+1 < c.count) : c.source i < c.raw.length :=
  lt_of_lt_of_le (g.safe.increasing (by omega : i < i+1) u) (g.inside u)

theorem tail (u : i < c.count) (v : c.raw.length ≤ c.source i) :
    i+1 = c.count ∧ c.source i = c.raw.length ∧ dummy c.raw = 1 := by
  have := g.safe.inside u
  have := dummy_le c.raw
  have w := g.true_rank (i := i)
  unfold source at *
  by_cases f : i+1 < c.count
  · have := w f; omega
  omega

theorem end_rank (u : i < c.count) : c.rank i ≤ c.total := by
  have := g.frame.distance (g.inside u) le_rfl
  have := g.frame.finish
  unfold rank
  omega

theorem rank_dist (l : i < j) (u : j < c.count) :
    c.rank i + (c.source j-c.source i) ≤ c.rank j :=
  g.frame.distance (g.safe.increasing l u).le (g.inside u)

theorem lt (l : i < j) (u : j < c.count) : c.rank i < c.rank j := by
  have := g.rank_dist l u
  have t : c.source i < c.source j := g.safe.increasing l u
  omega

theorem support (u : i+1 < c.count) (e : c.source i + 1 = c.source (i+1)) :
    Backed c.primary c.time c.limit (c.rank i) (c.rank (i+1)) (Arm.read c.raw (c.source i)) := by
  have q := (g.frame.extract (g.true_rank u)).2
  simpa only [Nat.zero_add,e,rank] using q

omit g in
theorem middle (h : changeTurn c.raw c.blocks) :
    (Arm.read c.raw (c.source (4*c.blocks+2))).guard := by
  unfold source old
  rw [show (4*c.blocks+2)/4 = c.blocks by omega,show (4*c.blocks+2)%4 = 2 by omega]
  exact h

theorem room (u : i+1 < c.count) (h : (Arm.read c.raw (c.source i)).guard) :
    c.rank i + 20 < c.rank (i+1) ∧
    primaryAt c.primary c.limit (c.rank i+20)+22 < primaryAt c.primary c.limit (c.rank (i+1)) := by
  have q := (g.frame.extract (g.true_rank u)).2
  rw [Nat.zero_add,Nat.zero_add] at q
  have m : c.source i+1 ≤ c.source (i+1) := g.safe.increasing (by omega) u
  let v := ordinal c.widths (c.source i+1)
  have low : v ≤ c.rank (i+1) := by
    have := g.frame.distance m (g.inside u)
    unfold v rank
    omega
  have high := g.end_rank u
  have s : ∃ h, 18 ≤ h ∧ Supply c.primary c.limit (c.rank i) v h := by
    cases a : Arm.read c.raw (c.source i) with
    | quiet d => rw [a] at h; contradiction
    | single d => rw [a] at h; contradiction
    | double d f =>
      rw [a] at q h
      exact ⟨d,of_decide_eq_true h,q⟩
  obtain ⟨r,rmin,x,y⟩ := s
  have e : ∀ {j k}, j ≤ k → k ≤ c.total →
      primaryAt c.primary c.limit j ≤ primaryAt c.primary c.limit k := by
    intro j k jk ub
    rcases jk.eq_or_lt with rfl|l
    · exact le_rfl
    exact (pos_lt l ub).le
  have := e low high
  have := e (show c.rank i+20 ≤ c.rank i+r+2 by omega) (by omega)
  exact ⟨by omega,by omega⟩

theorem ordered (u : i+1 < c.count) : c.index i < c.index (i+1) := by
  have l := g.lt (show i < i+1 by omega) u
  unfold index advance change
  by_cases h : changeTurn c.raw c.blocks ∧ i = 4*c.blocks+2
  · obtain ⟨q,rfl⟩ := h
    have := (g.room u (middle q)).1
    split_ifs <;> omega
  by_cases d : changeTurn c.raw c.blocks
  · have ne : i ≠ 4*c.blocks+2 := fun e => h ⟨d,e⟩
    simp only [d,true_and]
    split_ifs <;> omega
  simp [d,l]

theorem last_index : c.index (c.count-1) = c.rank (c.count-1) := by
  have := g.positive
  unfold index advance change count
  split <;> omega

theorem index_lt (u : i+1 < c.count) : c.index i < c.total := by
  have a := g.ordered u
  have := g.size
  have v := g.end_rank (show c.count-1 < c.count by omega)
  rw [← g.last_index] at v
  suffices h : ∀ j, i < j → j < c.count → c.index i < c.index j from
    (h (c.count-1) (by omega) (by omega)).trans_le v
  intro j l r
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (show i ≤ j by omega) with e|e
    · rwa [← e]
    exact (ih e (by omega)).trans (g.ordered r)

theorem turn : c.index (4*c.blocks-1)+4 ≤ c.index (4*c.blocks) := by
  have := g.positive
  have l : 4*c.blocks-1 < 4*c.blocks := by omega
  have u : 4*c.blocks < c.count := by unfold count; omega
  have t := g.lt l u
  have r := g.rank_dist l u
  have v : c.source (4*c.blocks-1)+4 ≤ c.source (4*c.blocks) ∨ changeTurn c.raw c.blocks :=
    g.safe.turn_space
  unfold index advance change
  by_cases d : changeTurn c.raw c.blocks
  · simp only [d,true_and]; split_ifs <;> omega
  have := v.resolve_right d
  simp [d]
  omega

end Good
end Timing
end
end CubicHP.Ratio.LocalPlan
