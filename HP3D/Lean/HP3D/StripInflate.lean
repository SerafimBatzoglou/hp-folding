module

public import HP3D.StripGate

/-! Insert any finite number of even stacks into one bridge. Only the original two ends of the bridge need pay the old link. Each split recovers one extra unit from omitted covalent bonds. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Dense

inductive Inflate : Flags → Flags → ℕ → Prop
  | stay (f : Flags) : Inflate f f 0
  | add {i : ℕ} {l : List ℕ} {g w : Flags} {n : ℕ} (f : Flags)
      (even : (i::l).length%2=0) (k : Inflate (false::g) w n) :
      Inflate (f++false::g) (initial f ++ (zeros (size (i::l)-1) ++ w))
        (gross (i::l)+1+n)

variable {M Z n j : ℕ} {f w : Flags} {c : Call}

theorem Gate.keep (h : Gate c j) (m : c.panel.meter+c.u ≤ M+897)
    (z : c.exit.length ≤ Z+1) :
    Segment (M+Z+1187) c.i j c.word c.amount := by
  apply Segment.one (Call.Ends.plain h.legal h.cost)
  have a := h.cost
  have b := cap_cross c.panel (entry j).panel
  have d := plain_bound c.exit
  unfold Call.amount
  omega

def firstFee (c : Call) (i : ℕ) (f : Flags) :=
  c.panel.across (row (decide (c.panel.y≠0)) i) + plainCost (initial f)

theorem start_stack (c : Call) (i : ℕ) (f : Flags)
    (m : c.panel.meter+c.u ≤ M+897) (z : f.length ≤ Z) :
    Segment (M+Z+1187) c.i (index (decide (c.panel.y≠0)) i) (c.inside++initial f)
      (c.panel.meter+c.u+firstFee c i f) := by
  let a := revise c (initial f) (firstFee c i f) (begins c i f).2.1
  have x : a.Ends (index (decide (c.panel.y≠0)) i) :=
    .plain (begins c i f) le_rfl
  refine Segment.one (c:=a) x ?_
  change c.panel.meter+c.u+firstFee c i f ≤ _
  have b := cap_cross c.panel (row (decide (c.panel.y≠0)) i)
  have r := plain_bound (initial f)
  rw [show (initial f).length=f.length+2 by simp [initial]] at r
  unfold firstFee
  omega

theorem Inflate.insert (u : Inflate f w n) (b : entry j ∈ allRows)
    (h : Gate c j) (e : c.exit=f)
    (m : c.panel.meter+c.u ≤ M+897) (z : f.length ≤ Z+1) :
    Segment (M+Z+1187) c.i j (c.inside++w) (c.amount+n) := by
  induction u generalizing c with
  | stay =>
    rw [← e] at z ⊢
    exact h.keep m z
  | @add i l g w n f even _ ih =>
    simp only [List.length_append,List.length_cons] at z even
    let p := decide (c.panel.y≠0)
    let k := rightFee j+plainCost (false::g)
    have first := start_stack (M:=M) (Z:=Z) c i f m (by omega)
    have ending (r : ℕ) :
        Segment (M+Z+1187) (index (!p) r) j (zeros (span r-1)++w) (pay r+(k+n)) := by
      let a := block (!p) r (false::g) k (by simp)
      have d : Gate a j := h.last b r (false::g) (by simp)
      have y : a.panel.meter+a.u ≤ M+897 := by
        change (entry a.i).panel.meter+0 ≤ _
        have := cap_meter a.i
        omega
      have x := ih d rfl y (by simp only [List.length_cons]; omega)
      rw [show a.amount=pay r+k from full ..,add_assoc (pay r) k n] at x
      exact x
    have mid := thread (M:=M+Z+1187) (by omega) p (!p) i l
      (by cases p <;> simp <;> omega) ending
    have t := first.join mid
    rw [List.append_assoc] at t
    apply t.less
    have x := h.split p i
    rw [e] at x
    have y := recovered f g
    unfold Call.amount firstFee
    unfold k
    unfold p at x
    omega

end Detour.Library.Dense

end HP3D.Profile.Runs.Strip
