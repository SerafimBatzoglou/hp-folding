module

public import HP3D.LowMatch

/-! In either scan the marked arcs for starts of unmatched runs cannot be consecutive. Verify the two vertex indicators on all 2,621 compact arcs. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

namespace Starts

def mark (n : ℕ) (u : VertexId) := n.testBit u.val
def separated (k n : ℕ) (j : ArcId) :=
  !bit k j || (!mark n (src j) && mark n (dst j))

def forward : ℕ := 0x4000100400000000010209001200060000200002210006006003003104000100800002000600000600000000000044080000200018000006000020018000601010010000c00000300000804000008000600000180020000400000003000010060000
def backward : ℕ := 0x1000432000000618001020004000600600000190000060060030030010294864000000798001e1800000190c80120000000007860001e180000000600018000040003c30000f0c000000000000001e180007860000001e400000f0c0000000000000

def pair (j : ArcId) := separated 29 forward j && separated 315 backward j
def check (i : ℕ) := if e : i < 2621 then pair ⟨i,e⟩ else false

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem passed : (List.range 2621).all check := by decide +kernel

theorem checked (j : ArcId) : separated 29 forward j ∧ separated 315 backward j := by
  obtain ⟨i,e⟩ := j
  have q := List.all_eq_true.mp passed i (List.mem_range.mpr e)
  rwa [check,dite_eq_left e,pair,Bool.and_eq_true] at q

def value (n : ℕ) (u : VertexId) : ℝ := if mark n u then 1 else 0

theorem local_bound (b x y : Bool) (v : ℝ) (p : 0 ≤ v)
    (c : !b || (!x && y)) :
    2*(v * if b then 1 else 0) ≤
      v + v * ((if y then 1 else 0)-(if x then 1 else 0)) := by
  cases b <;> cases x <;> cases y <;> simp at c ⊢ <;> linarith only [p]

theorem half {p : ArcId → ℝ} (h : Flow p) {k n : ℕ} (q : ∀ j, separated k n j) :
    2 * col p k ≤ 1 := by
  apply le_trans (b:=(∑ j, p j) + ∑ j, p j * (value n (dst j)-value n (src j)))
  · rw [col,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    exact local_bound _ _ _ _ (h.nonneg j) (q j)
  rw [h.mass,h.balance,add_zero]

end Starts

namespace Flow
variable {p : ArcId → ℝ} (h : Flow p)
include h

theorem unit (i : ℕ) : col p i ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact sum_nonneg fun j _ =>
      mul_nonneg (h.nonneg j) (by split <;> norm_num)
  exact le_trans (sum_le_sum fun j _ => mul_le_of_le_one_right (h.nonneg j)
    (by split <;> norm_num)) h.mass.le

theorem separated : 2*col p 29 ≤ 1 ∧ 2*col p 315 ≤ 1 :=
  ⟨Starts.half h (n:=Starts.forward) fun j => (Starts.checked j).1,
   Starts.half h (n:=Starts.backward) fun j => (Starts.checked j).2⟩

end Flow

end
end HP3D.Profile.Compact
