module

public import HP3D.SixMiddle

/-! Locate the cut and mark sets on a row at arbitrary integer offset. Endpoints of distinct chunks are disjoint. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts
noncomputable section
namespace MaskRows

def west (f : Bool) (c : Chunk) := if f then c.markL else c.cutL
def east (f : Bool) (c : Chunk) := if f then c.markR else c.cutR

def one (f : Bool) (b : ℤ) (c : Chunk) : Finset ℤ :=
  (if west f c then {b} else ∅) ∪ (if east f c then {b+c.n-1} else ∅)

def mask (f : Bool) (b : ℤ) : List Chunk → Finset ℤ
  | [] => ∅
  | c::l => one f b c ∪ mask f (b+c.n) l

def number (f : Bool) := if f then marks else cuts

variable {x b : ℤ} {f : Bool} {c : Chunk} {l : List Chunk}

theorem at_one : x ∈ one f b c ↔
    (x=b ∧ west f c=true) ∨ (x=b+c.n-1 ∧ east f c=true) := by
  unfold one
  cases west f c <;> cases east f c <;> simp

theorem one_card (f : Bool) (b : ℤ) (c : Chunk) : (one f b c).card = number f c := by
  have t := c.wide
  have n : b ≠ b+c.n-1 := by omega
  cases f <;> simp only [number,marks,cuts,one,west,east,ite_false,Bool.false_eq_true,ite_true]
  · cases c.cutL <;> cases c.cutR <;> simp [n]
  cases c.markL <;> cases c.markR <;> simp [n]

theorem inside (e : x ∈ mask f b l) : b ≤ x ∧ x < b + tally Chunk.n l := by
  induction l generalizing b with
  | nil => simp [mask] at e
  | cons c l ih =>
    have := c.wide
    rw [tally_cons]
    rcases mem_union.mp e with g|g
    · have := at_one.mp g
      omega
    have := ih g
    omega

theorem card (f : Bool) (b : ℤ) (l : List Chunk) :
    (mask f b l).card = tally (number f) l := by
  induction l generalizing b with
  | nil => rfl
  | cons c l ih =>
    rw [mask,card_union_of_disjoint,one_card,ih,tally_cons]
    apply Finset.disjoint_left.mpr
    intro x e h
    have := at_one.mp e
    have := inside h
    have := c.wide
    omega

theorem append (f : Bool) (b : ℤ) (l r : List Chunk) :
    mask f b (l++r) = mask f b l ∪ mask f (b+tally Chunk.n l) r := by
  induction l generalizing b with
  | nil => simp [mask,tally]
  | cons c l ih =>
    rw [List.cons_append,mask,mask,ih,tally_cons,Nat.cast_add,← add_assoc,union_assoc]

theorem translate (f : Bool) (b d x : ℤ) (l : List Chunk) :
    x ∈ mask f (b+d) l ↔ x-d ∈ mask f b l := by
  induction l generalizing b with
  | nil => simp [mask]
  | cons c l ih =>
    rw [mask,mask,mem_union,mem_union,at_one,at_one,show b+d+c.n=b+c.n+d by omega,ih]
    rw [show (x=b+d) ↔ x-d=b by omega,show (x=b+c.n+d-1) ↔ x-d=b+c.n-1 by omega]

def rangeHits (f : Bool) (l : List Chunk) (x s : ℕ) :=
  ((mask f 0 l).filter (fun u => (x:ℤ) ≤ u ∧ u < (x:ℤ)+s)).card

theorem hits_ge {a b c : List Chunk} {i s : ℕ} (p : i ≤ tally Chunk.n a)
    (q : tally Chunk.n (a++b) ≤ i+s) (f : Bool) :
    tally (number f) b ≤ rangeHits f (a++b++c) i s := by
  rw [← card f (0+tally Chunk.n a) b]
  apply card_le_card
  intro x e
  have g := inside e
  simp [tally] at q
  unfold tally at g
  exact mem_filter.mpr ⟨by rw [append,append]; exact mem_union_left _ (mem_union_right _ e),
    by unfold tally at p; omega⟩

end MaskRows
end

end Tiles

end HP3D.Profile.Runs
