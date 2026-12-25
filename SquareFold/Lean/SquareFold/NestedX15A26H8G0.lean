module

public import SquareFold.NestedReplay

/-! Exclude a cleared group of size 8 at the first slot with 26 centers
and 15 midpoints. The trace expands to an ordinary Lean proof. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
variable {X Y : ℕ → ℕ}

set_option maxHeartbeats 32000000
set_option maxRecDepth 20000

theorem Wheel.noPeak15_26_8 (p : Wheel X Y 15 26 11)
    (q : NoRoutes X Y (gain 15 0 8) 15 11) (mark : Y 0 + 8 ≤ X 1) : False := by
  have m : Proof.Le X Y 15 1 15 56 := by
    simp only [Proof.Le,Proof.read,show ¬ 15 < 15 by decide,show 1 < 15 by decide,
      ite_true,ite_false,Nat.sub_self]
    omega
  nested_replay p q m "
0 0 64 0
0 4 76 5 0 0
1 15 56 1
12 1 50 5 12 0
15 0 64 2 0
15 4 76 7 4 1
12 15 42 7 3 2
12 4 54 7 6 5
4 23 69 11 4 1 4 4 1 8 1 0
23 12 67 11 1 0 8 1 0 4 4 1
12 23 59 7 7 8
23 23 62 7 9 10
99 0 0 8 11
"

end SquareFold.Swing.Arcs
