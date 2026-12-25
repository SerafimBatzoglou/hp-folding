module

public import HP3D.DepthConnector

/-! A nonempty sequence of variable-depth blocks. Keep their exact gap word and account separately for backbone edges on the joining paths. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Block
variable {k : ℕ} (b : Block k)

def count := b.toChoice.used k
def area (x z : ℤ) := band x z b.n b.toChoice.low (b.toChoice.high k)
noncomputable def sites (x z : ℤ) := (b.ok.filled x z).2.choose

theorem placed (x z : ℤ) : Lower.Placed (solid b.count) (b.area x z)
    (pt x b.first z) (pt (x+b.n-1) b.last z) (b.count-1) (b.sites x z) :=
  (b.ok.filled x z).2.choose_spec.1

theorem mem {x z : ℤ} {v : Cell} : site v ∈ b.sites x z ↔ v ∈ b.area x z := by
  constructor
  · intro h
    have u := (Returns.Tube.witness (b.placed x z) h).1
    rwa [cell_site] at u
  exact (b.ok.filled x z).2.choose_spec.2 v

theorem tail (x z : ℤ) : site (pt (x+b.n-1) b.last z) ∈ b.sites x z :=
  b.mem.mpr (footprint (b.placed x z)).2

theorem lengths : 2 ≤ b.n ∧ b.n ≤ b.count ∧ b.count ≤ b.m :=
  ⟨b.ok.wide,b.ok.consume.1,b.ok.consume.2.1⟩

end Block

inductive Row (k : ℕ) where
  | last (b : Block k)
  | cons (b : Block k) (w : Gaps) (ends : Ends w) (s : Row k)

namespace Row
variable {k : ℕ}

def first : Row k → ℤ
  | .last b | .cons b _ _ _ => b.first
def final : Row k → ℤ
  | .last b => b.last
  | .cons _ _ _ s => s.final
def blocks : Row k → List (Block k)
  | .last b => [b]
  | .cons b _ _ s => b :: s.blocks
def word : Row k → Gaps
  | .last b => solid b.count
  | .cons b w _ s => solid b.count ++ w ++ s.word
def len : Row k → ℕ
  | .last b => b.n
  | .cons b _ _ s => b.n+s.len
def turns : Row k → ℕ
  | .last b => b.count-1
  | .cons b _ _ s => b.count-1+6+s.turns
def paid : Row k → ℕ
  | .last _ => 0
  | .cons _ w _ s => w.length-positives w+s.paid
noncomputable def sites (x z : ℤ) : Row k → Finset Site
  | .last b => b.sites x z
  | .cons b _ _ s => b.sites x z ∪ sites (x+b.n) z s

theorem wide (s : Row k) : 2 ≤ s.len := by
  cases s with
  | last c => exact c.lengths.1
  | cons c _ _ _ => exact c.lengths.1.trans (Nat.le_add_right ..)

theorem cheap (s : Row k) : s.turns ≤ 7*s.word.length := by
  induction s with
  | last b => simp [turns,word,solid]; omega
  | cons b _ _ s ih =>
    have := b.lengths
    simp only [turns,word,solid,List.length_append,List.length_replicate]
    omega

theorem debit (s : Row k) :
    s.word.length ≤ positives s.word + s.paid + (s.blocks.map (fun b => b.count-1)).sum := by
  induction s with
  | last b => simp [word,solid,blocks,paid]
  | cons b w e s ih =>
    simp only [word,blocks,paid,List.length_append,positives_add,solid,List.length_replicate,
      List.map_cons,List.sum_cons]
    omega

end Row

end HP3D.Profile.Runs.Depth
