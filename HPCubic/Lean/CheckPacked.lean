import CubicHP.Frontiers.Proof20

/-! Negative controls for the packed Lean verifier. Use a single
root and the 36-edge witness of the first row of p20_0. -/
namespace CubicHP.Ratio.Frontier.Packed
open Data
set_option maxHeartbeats 5000000

def trace0 : ℕ :=
  0x30600180000c000040000000c180060000000000000000030600180000c000040000000c1800600000000000000000300000000000000040000000c000060000000000000000014000000000c000980000000500002800000001d000000014000000000c000040000028500142800000001c000000000000000000c0000400000000000000000000003000000030600180000c000040000000c180060000000000000000030600180000c000040000000c1800600000000000000000300000000000000040000000c000060000000000000000014000000000c000980000000500002800000001d000000014000000000c000040000028500142800000001c000000000000000000c0000400000000000000000000003000000030600180000c000040000000c180060000000000000000030600180000c000040000000c1800600000000000000000300000000000000040000000c000060000000000000000000000000000c000040000000000000000000001c000000000000000000c000040000000000000000000001c000000000000000000c0000400000000000000000000002

example : check g20 d20 40 0 trace0 = true := by decide +kernel

-- Out of range at the first edge, then at the last.
example : check g20 d20 40 0 (trace0 ||| 1023) = false := by decide +kernel
example : check g20 d20 40 0 (trace0 ||| (1023 <<< (94*35))) = false := by decide +kernel

-- A false restart, a root with the wrong direct bit and a spurious
-- extra unit of completion credit, even though it relaxes the debt test.
example : check g20 d20 40 0 (trace0 - 2) = false := by decide +kernel
example : check g20 d20 40 0 (trace0 - 1) = false := by decide +kernel
example : check g20 d20 40 0 (trace0 + (1 <<< 17)) = false := by decide +kernel

-- False intermediate completion on the empty prefix, then a one-unit
-- larger loss at a tight edge.
example : check g20 d20 40 0 (trace0 + (1 <<< 10)) = false := by decide +kernel
example : check g20 d20 40 0 (trace0 + (1 <<< 24)) = false := by decide +kernel

-- The first successor has old debt 72. Lowering it by one breaks
-- the debt inequality. An unearned suffix must also be rejected.
def modified (s : Card) (i : ℕ) : Card := if i = 2 then s else d20 i

example : check g20 (modified {d20 2 with debt := 71}) 40 0 trace0 = false := by decide +kernel
example : check g20 (modified {d20 2 with held := ⟨[(2,127)],[],[],[]⟩}) 40 0 trace0 = false :=
  by decide +kernel

-- A truncated batch cannot prove the declared half-open range.
example : recheck g20 d20 40 2 0 [trace0] = false := by decide +kernel

end CubicHP.Ratio.Frontier.Packed
