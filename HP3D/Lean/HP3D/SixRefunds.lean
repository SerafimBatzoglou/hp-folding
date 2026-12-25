module

public import HP3D.SixMarks

/-! Sum the same-row refunds while retaining only a constant error at the two ends. These estimates also hold for any contiguous sublist. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

def tally (f : Chunk → ℕ) (l : List Chunk) := (l.map f).sum

def adjacentSum (f : Chunk → Chunk → ℕ) : List Chunk → ℕ
  | [] | [_] => 0
  | a::b::s => f a b + adjacentSum f (b::s)

def cuts (c : Chunk) := c.cutL.toNat + c.cutR.toNat
def marks (c : Chunk) := c.markL.toNat + c.markR.toNat
def special (c : Chunk) := if c.m=3 then 1 else 0
def short (c : Chunk) := if c.m=3 ∨ c.m=4 then 1 else 0
def cutPair (a b : Chunk) := (a.cutR && b.cutL).toNat
def markPair (a b : Chunk) := (a.markR && b.markL).toNat

theorem count_mark (c : Chunk) : marks c + c.hole.toNat = special c := by
  cases e : c.mark with
  | none => by_cases z : c.m=3 <;> simp [marks,special,Chunk.markL,Chunk.markR,Chunk.hole,e,z]
  | some b =>
    have z := c.special (by simp [e])
    cases b <;> simp [marks,special,Chunk.markL,Chunk.markR,Chunk.hole,e,z]

theorem tally_cons (f : Chunk → ℕ) (a : Chunk) (s : List Chunk) :
    tally f (a::s) = f a + tally f s := by simp [tally]

variable {a b : Chunk} {s : List Chunk} {f : Bool}

theorem cut_bound (a b : Chunk) :
    a.cutR.toNat + b.cutL.toNat ≤ 1 + cutPair a b := by
  unfold cutPair; cases a.cutR <;> cases b.cutL <;> decide

theorem missing_bound (h : Facing a b) :
    a.cutR.toNat + a.hole.toNat + (b.cutL.toNat + b.hole.toNat) ≤ 2 := by
  have e : a.hole.toNat + b.cutL.toNat ≤ 1 := by
    cases z : a.hole
    · simpa using Returns.bit b.cutL
    rw [h.missedR z]; decide
  have d : b.hole.toNat + a.cutR.toNat ≤ 1 := by
    cases z : b.hole
    · simpa using Returns.bit a.cutR
    rw [h.missedL z]; decide
  omega

theorem account (h : Planned (a::s) f) :
    tally cuts (a::s) ≤ adjacentSum cutPair (a::s) + (a::s).length + a.cutL.toNat ∧
    tally cuts (a::s) + 2*tally special (a::s) ≤ 2*tally marks (a::s) +
      2*(a::s).length + a.cutL.toNat + a.hole.toNat := by
  induction s generalizing a f with
  | nil =>
    have := Returns.bit a.cutR
    have := Returns.bit a.hole
    have := count_mark a
    simp only [tally,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,
      List.length_nil,adjacentSum,cuts]
    omega
  | cons b s ih =>
    obtain ⟨g,_,p⟩ := h
    have r := ih p
    have := count_mark a
    have := missing_bound g
    have := cut_bound a b
    rw [tally_cons,adjacentSum,List.length_cons,tally_cons special,tally_cons marks,cuts]
    omega

theorem refunds (h : Planned s f) :
    tally cuts s ≤ adjacentSum cutPair s + s.length + 1 ∧
    tally cuts s + 2*tally special s ≤ 2*tally marks s + 2*s.length + 2 := by
  cases s with
  | nil => simp [tally]
  | cons a s =>
    have := account h
    have := Returns.bit a.cutL
    have := Returns.bit a.hole
    omega

theorem preferred (h : Matched true a b) :
    special a + special b ≤ 1 + markPair a b := by
  unfold special
  split_ifs with x y
  · obtain ⟨l,r⟩ := h rfl x y
    simp [markPair,l,r]
  all_goals omega

theorem partners (h : Planned (a::s) f) :
    2*tally special (a::s) ≤ 2*adjacentSum markPair (a::s) + (a::s).length +
      (if f then 1 else 2*special a) := by
  induction s generalizing a f with
  | nil =>
    have t : special a ≤ 1 := by unfold special; split <;> decide
    simp only [tally,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,List.length_cons,
      List.length_nil,adjacentSum]
    split <;> omega
  | cons b s ih =>
    obtain ⟨_,m,t⟩ := h
    have y := ih t
    rw [tally_cons,adjacentSum,List.length_cons]
    cases f <;> simp only [Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,
      ite_false] at y ⊢
    · omega
    have := preferred m
    omega

theorem matched_count (h : Planned s f) :
    2*tally special s ≤ 2*adjacentSum markPair s + s.length + (if f then 1 else 2) := by
  cases s with
  | nil => simp [tally]
  | cons a s =>
    have := partners h
    have t : special a ≤ 1 := by unfold special; split <;> decide
    split_ifs at * <;> omega

end Tiles

end HP3D.Profile.Runs
