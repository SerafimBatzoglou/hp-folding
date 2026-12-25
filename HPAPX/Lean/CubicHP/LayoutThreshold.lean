module

public import CubicHP.LayoutChoice
public import CubicHP.StackSetup

/-! Flat gate program for the actual threshold family from the numerical setup and source bits. -/
@[expose] public section
namespace CubicHP.Wires.Layout

open Clause Amplify

open Machine Sim BinarySource Ratios
variable {T : Task} (H : Hardware T) {n : ℕ}

def branch (src : List Bool) (t s w c : ℕ) (endBit : Bool → Bool) (j : Fin (n+1)) :
    Gen (Fin (bits n)) :=
  let x := Hardware.start n
  let p := tape src j
  let verify := device H.first x p (.inr (head 0,some true)) t
  let read := fun i => device H.second x p (.inr (Enumeration.atIndex w i,some true)) s
  join (· && ·) verify
    (join (fun a _ => endBit a) (compare x w c read) (constant x false))

def selector (src : List Bool) (n t s w c : ℕ) (endBit : Bool → Bool) : Gen (Fin (bits n)) :=
  let b := branch H (n := n) src t s w c endBit
  choose (fun j => expr (.var (finSumFinEquiv (.inr j)))) b (b 0) (List.finRange (n+1))

variable (i : T.Input)

theorem makes_branch (u v a : ℕ) (j : Fin (n+1)) :
    Makes (H.branch i u v a j) (branch H (T.enc i) (H.testTime i n) (H.scoreTime i n)
      (H.width i n) (limit T.maximize u v a) (interpret T.maximize u a) j) := by
  apply Makes.join
  · apply generates
  apply Makes.join
  · apply makes_compare
    intro k
    apply generates
  · apply Makes.last

theorem makes_selector (n u v a : ℕ) :
    Makes (H.select i n u v a) (selector H (T.enc i) n (H.testTime i n) (H.scoreTime i n)
      (H.width i n) (limit T.maximize u v a) (interpret T.maximize u a)) :=
  makes_choose (fun _ => Makes.last _) (makes_branch H i u v a) (makes_branch H i u v a 0) _

variable (A : T.Approximation) (r : Factor) (j : Fin (Machine.levels A r))

def program :=
  let n := length A i
  selector H (T.enc i) n (H.testTime i n) (H.scoreTime i n)
    (H.width i n) (Stack.Scale.cutoff A r i j.val)
    (interpret T.maximize ((precision A.B r+1)^j.val) (T.value i.val (A.seed i))) (bits n) slot

theorem family : lower (H.family A r i j) = program H i A r j :=
  makes_selector H i (length A i) ((precision A.B r+1)^j.val) ((precision A.B r)^j.val)
    (T.value i.val (A.seed i)) id

theorem budget : (program H i A r j).rows.length ≤ (H.budget A.bound).eval i.val.length := by
  rw [← family,size]
  exact H.gates i A.bound (A.seed i) _ _ j.val

theorem constraints (k : Fin (H.family A r i j).compile.problem.rows) :
    (∀ p, ((H.family A r i j).compile.problem.data.address k p).val =
      bits (length A i) + (program H i A r j).rows.length -
        (port (bits (length A i)) (program H i A r j) k.val p + 1)) ∧
    (∀ z, (H.family A r i j).compile.problem.data.accepts k z = check (program H i A r j) k.val z) := by
  rw [← family,size]
  obtain ⟨a,b⟩ := compiled (H.family A r i j) k
  refine ⟨fun p => ?_,b⟩
  rw [index,a,((H.family A r i j).counts).2]

end CubicHP.Wires.Layout
