import CubicHP.Normalizer

/-! Check shared endpoint tables on a reversible graph with nontrivial incoming ports. -/
open CubicHP.PortWalk CubicHP.Amplify

abbrev Two := Fin 2
private def G : CubicHP.PortWalk.Graph Two Two := ⟨Equiv.prodComm _ _,fun _ => rfl⟩

private def S : CubicHP.PortWalk.System Two Two Two where
  graph := G
  rel e p := if e.1 = p.1 ∧ e.2 = p.2 then 1 else 0
  reverse e u v := by simp [G,and_comm]

private def y (a b : ℕ) (v : Two) : Table Two Two 1 :=
  fun i t => if (if v = 0 then a else b).testBit (2*i.val+(t 0).val) then 1 else 0

def main : IO Unit := do
  let o := (Numbering.fin 2).order
  for a in [:16] do
    for b in [:16] do
      let x := S.round o (y a b)
      let mut line := ""
      for v in List.finRange 2 do
        for t in List.ofFn ((finFunctionFinEquiv (m := 2) (n := 3)).symm) do
          for k in List.finRange 3 do
            let w := (v,t,k)
            let answer := (S.power 1).rel w (y a b v,y a b ((S.power 1).dst w))
            line := line ++ (if answer = 1 then "1" else "0")
      IO.println s!"{a} {b} {(x 0).val} {(x 1).val} {line}"
