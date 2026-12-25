module

public import SquareFold.NestedReplay

/-! Exclude a cleared group of size 10 at the first slot with 26 centers
and 14 midpoints. The trace expands to an ordinary Lean proof. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
variable {X Y : ℕ → ℕ}

set_option maxHeartbeats 32000000
set_option maxRecDepth 20000

theorem Wheel.noPeak14_26_10 (p : Wheel X Y 14 26 11)
    (q : NoRoutes X Y (gain 14 0 10) 14 11) (mark : Y 0 + 10 ≤ X 1) : False := by
  have m : Proof.Le X Y 14 1 14 54 := by
    simp only [Proof.Le,Proof.read,show ¬ 14 < 14 by decide,show 1 < 14 by decide,
      ite_true,ite_false,Nat.sub_self]
    omega
  nested_replay p q m "
0 0 64 0
1 14 54 1
12 1 50 5 12 0
14 17 76 5 0 1
12 14 40 7 2 1
12 17 52 7 4 3
6 23 71 11 9 0 6 3 1 6 1 0
23 12 66 11 1 0 9 1 0 3 3 1
17 6 66 11 0 1 9 1 0 3 3 1
17 23 73 7 8 6
23 17 54 7 7 5
23 23 63 7 10 9
99 0 0 8 11
"

end SquareFold.Swing.Arcs
