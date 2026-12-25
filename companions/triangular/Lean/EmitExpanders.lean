import CubicHP

/-! Probe the actual constants and recursive graph, including ports
    beyond machine word size and both sides of power boundaries. -/
open CubicHP CubicHP.Mix

private def checkAt (n : ℕ) (hn : 0 < n) : IO Unit := do
  let d := degree
  let N := d^Nat.clog d n
  let mut x := 129017
  for i in List.range 9 do
    x := (x * 18446744073709551629 + (i+19)) % (d*d*d*d)
    let v := if i == 0 then 0 else if i == 1 then n-1 else x % n
    let u : Fin n := ⟨v%n,Nat.mod_lt _ hn⟩
    for slot in [0,(N-1)/n,N/n,(x/n)%d,d-1] do
      for c in [0,1,d-1,x%d] do
        let p := (slot*d+c) % (d*d)
        let port : Fin (degree*degree) := ⟨p,Nat.mod_lt _ (by decide +kernel)⟩
        let q := routing graphs (by decide +kernel) n (u,port)
        IO.println s!"{n} {u.val} {port.val} {q.1.val} {q.2.val}"

def main : IO Unit := do
  let d := degree
  for n in [1,2,19,257,65537,d-1,d,d+1,d*d-1,d*d,d*d+1,2*d*d+53,d^3+17] do
    if h : 0 < n then checkAt n h
