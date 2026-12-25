import FccHP.VerifierRecovery

/-! Dump actual small circuit networks, predicate tables, encodings and indexed binary edge queries. -/
open FccHP FccHP.Verifier FccHP.Protect

def identity : Circuit 1 0 where
  left := Fin.elim0
  right := Fin.elim0
  op := Fin.elim0
  out := .inl 0
  left_lt := by intro i; exact Fin.elim0 i
  right_lt := by intro i; exact Fin.elim0 i

def both (neg : Bool) : Circuit 2 2 where
  left := ![.inl 0,.inr 0]
  right := ![.inl 1,.inr 0]
  op := ![fun a b => a ^^ b,fun a b => if neg then !a else a ^^ b]
  out := .inr 1
  left_lt := by intro i; fin_cases i <;> simp [earlier]
  right_lt := by intro i; fin_cases i <;> simp [earlier]

def chain : Circuit 3 2 where
  left := ![.inl 2,.inr 0]
  right := ![.inl 1,.inl 0]
  op := ![fun a b => !a || b,fun a b => a && b]
  out := .inr 1
  left_lt := by intro i; fin_cases i <;> simp [earlier]
  right_lt := by intro i; fin_cases i <;> simp [earlier]

def vec (n k : ℕ) : Bits n := fun i => k.testBit i.val

def runSmall {t n : ℕ} (C : Circuit t n) : IO Unit := do
  let G := network C
  let S := C.source
  IO.println s!"N {t} {n} {prime t} {length t} {S.vars} {S.tests}"
  for s in List.finRange G.rows.size do
    let r := G.rule (G.rows.id.symm s)
    let addr := fun j => (G.wires.id (r.name j)).val
    let mut mask := 0
    for i in [0:16] do
      if r.pass (vec 4 i) then mask := mask + 2^i
    IO.println s!"R {addr 0} {addr 1} {addr 2} {addr 3} {mask}"
  for w in [0:2^t] do
    let x := vec t w
    let a := C.extend x
    let mut row := ""
    for i in List.finRange G.wires.size do
      row := row ++ (if a (G.wires.id.symm i) then "1" else "0")
    IO.println s!"W {w} {(C.accept x).toNat} {row}"
  for z in [0:256] do
    let i : Fin S.tests := ⟨(z*7919+3)%S.tests,Nat.mod_lt _
      (Nat.lt_of_lt_of_le (length_pos t) G.enough)⟩
    let G' := S.src.graph
    let sym := fun b => (Iterate.booleans 4).symm (vec 4 b)
    let got := G'.test i (sym (z/16),sym (z%16))
    IO.println s!"E {z} {i.val} {(G'.left i).val} {(G'.right i).val} {got.val}"

def main : IO Unit := do
  runSmall identity
  runSmall (both true)
  runSmall (both false)
  runSmall chain
