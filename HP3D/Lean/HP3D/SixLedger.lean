module

public import HP3D.SixMoney

/-! Refunds in contact units. Keep missing-site charges, geometric refunds and restored chain edges distinct for the eventual volume calculation. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns FaceRows Parse
noncomputable section
namespace Accounts

def removal (l : List Chunk) := 9*tally cuts l + 12*tally special l

def refund (l : List Chunk) := adjacentSum cutPair l + tally short l +
  2*tally marks l + adjacentSum markPair l

def reserve (u v : ℕ) (l : List Chunk) :=
  tangent u v (tally Chunk.n l) (tally cuts l)
    (tally special l - (l.length:ℝ) + tally cuts l / 2)

theorem occupancy (l : List Chunk) :
    3*tally Chunk.n l = tally Chunk.m l + tally cuts l + tally special l := by
  induction l with
  | nil => simp [tally]
  | cons c l ih =>
    have e := c.count
    have v := count_mark c
    have := c.wide
    have := Returns.bit c.cutL
    have := Returns.bit c.cutR
    have := Returns.bit c.markL
    have := Returns.bit c.markR
    simp only [tally_cons,cuts] at ih ⊢
    unfold Chunk.l Chunk.r at e
    unfold marks at v
    omega

theorem refunded {l : List Chunk} (p : Planned l true) :
    2 * (tally cuts l + tally short l + 3*tally special l) + tally cuts l * 2 ≤
      2*refund l + 7*l.length + 7 := by
  have := refunds p
  have := matched_count p
  simp only [ite_true] at this
  unfold refund
  omega

theorem base {l : Line} (p : Done l) (u v : ℕ) :
    row u v l.chunks + FaceRows.bonds l.word + removal l.chunks ≤
      (33:ℝ)/2*l.len + refund l.chunks + reserve u v l.chunks + restored l + 4 := by
  have e := refunded p.2.1
  have a := occupancy l.chunks
  have d : FaceRows.bonds l.word + l.chunks.length =
      tally Chunk.m l.chunks + restored l := p.1.covalent
  have j := congrArg (Nat.cast (R:=ℝ)) a
  have k := congrArg (Nat.cast (R:=ℝ)) d
  have g := Nat.cast_le (α:=ℝ) |>.mpr e
  rw [Line.length]
  unfold row due lineBase reserve removal
  push_cast at j k g ⊢
  linarith only [j,k,g]

theorem streak_bound (s : List ℕ) (b : Bool) : requests b s ≤ s.length := by
  induction s generalizing b with
  | nil => exact le_rfl
  | cons m s ih =>
    have := ih (nextBit b m)
    rw [requests,List.length_cons]
    split <;> omega

def loss (m s : ℕ) (w y z r : ℤ) (l : Line) (n : ℕ) :=
  if y+8 ≤ r ∧ r+6 ≤ z then Parse.debt m s w l else n+1

variable {l : Line} {p q a : Gaps} {rev : Bool} {m : ℕ}

theorem both (t : Part (orient rev a) p l q) (d : Dense m (orient rev a))
    (s : ℕ) (w y z r : ℤ) :
    let g := band s w y z r
    let e := loss m s w y z r l a.length
    positives a ≤ l.chunks.length + along 0 (served g countRun) l + e ∧
    requests true (sizes 1 a) ≤ along 0 (served g countHH) l + e ∧
    along 0 (served g countRun) l ≤ a.length := by
  dsimp only [loss]
  split
  · rename_i b
    have := t.service_bounds d b.1 b.2 w s
    omega
  have := streak_bound (sizes 1 a) true
  have := size_count a 1
  have n := (Parse.oriented rev a).2.2
  rw [t.1,List.length_append,List.length_append] at n
  have := LocalPath.slots_count a
  have := Parse.charge run_le l (band s w y z r) 0
  omega

end Accounts
end

end Tiles

end HP3D.Profile.Runs
