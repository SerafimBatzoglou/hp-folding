import CubicHP.StackAllSizes

/-! A small executable amplifier for checking the composition order and sizes.
The exhaustive fallback is only for this fixture. -/
open CubicHP CubicHP.Amplify CubicHP.Machine.Stack Computability

private def table (r v : ℕ) (positive : 0 < r) (force : Bool) : Problem where
  rows := r
  vars := v+1
  pos := positive
  data := {
    address i a := ⟨(i.val+a.val)%(v+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
    accepts i x := !force || decide (i.val ≠ 0) || decide (x 0 = 0) }

private def nextProblem (p : Problem) :=
  table (2*p.rows) (p.rows%6) (Nat.mul_pos (by decide) p.pos) false

private def guess (p : Problem) (z : (nextProblem p).State) : p.State :=
  fun i => let j := (2*i.val+1+p.rows)%(p.rows%6+1)
           let b := z ⟨j,Nat.mod_lt _ (Nat.succ_pos _)⟩
           if (i.val + p.rows/3)%2 = 0 then b else Clause.neg b

private def options (p : Problem) (z : (nextProblem p).State) : List p.State :=
  guess p z :: List.ofFn finFunctionFinEquiv.symm

private def check (p : Problem) (z : p.State) := decide (p.errors z = 0)

private def repair (p : Problem) (z : (nextProblem p).State) :=
  ((options p z).find? (check p)).getD (fun _ => 0)

private theorem correct (p : Problem) (sat : p.Sat) (z : (nextProblem p).State) :
    p.errors (repair p z) = 0 := by
  unfold repair
  cases e : (options p z).find? (check p) with
  | some y =>
    have h := List.find?_some e
    unfold check at h
    exact of_decide_eq_true h
  | none =>
    obtain ⟨y,h⟩ := sat
    have mem : y ∈ options p z :=
      List.mem_cons_of_mem _ (List.mem_ofFn.mpr (finFunctionFinEquiv.symm.surjective y))
    exact False.elim (List.find?_eq_none.mp e y mem (decide_eq_true ((p.exact_iff y).mpr h)))

private def sample : Amplifier 1 6 where
  step p := ⟨nextProblem p,repair p⟩
  positive := by decide
  complete p _ := ⟨fun _ => 0,fun _ => rfl⟩
  growth p := Nat.mul_le_mul_right _ (by decide : 2 ≤ 6)
  space p := by
    change p.rows%6+1 ≤ 6*p.rows
    have := p.pos
    omega
  contracts p h z _ := by
    change 2 * p.errors (repair p z) * _ ≤ _
    rw [correct p h z]
    simp

private def word {n : ℕ} (x : Clause.Assignment n) :=
  String.join ((List.ofFn x).map (fun b => toString b.val))

def main : IO Unit := do
  for i in [:258] do
    for b in [2,3,4,5,7,16,31,257] do
      let j := Nat.clog b i
      let k := Nat.findGreatest (fun t => 0 < (i-1)/b^(t-1)) i
      IO.println s!"L {i} {b} {j} {b^j} {k} {(encodeNat (i-1)).length}"
  for i in [:24] do
    let p := table (i+1) (2+i%4) (Nat.succ_pos _) true
    let a := sample.amplify p
    IO.println s!"A {p.rows} {p.vars} {Amplifier.rounds p} {a.out.rows} {a.out.vars}"
    for j in [:Amplifier.rounds p+1] do
      let q := (sample.run p j).out
      IO.println s!"P {j} {q.rows} {q.vars} {(problemBits q).length} {room (max q.rows q.vars)}"
    for mask in [:2^a.out.vars] do
      let z : a.out.State := fun j => if mask.testBit j.val then 1 else 0
      IO.println s!"B {mask} {word (a.back z)}"
