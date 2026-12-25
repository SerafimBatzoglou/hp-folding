import FccHP.ValuationMain

/-! Exhaust small objective circuits and rational comparisons. -/
open FccHP FccHP.Verifier FccHP.Threshold FccHP.Valuation

def circuit : Circuit 4 2 where
  left := ![.inl 0,.inr 0]
  right := ![.inl 1,.inl 2]
  op := ![fun a b => a ^^ b,fun a b => a || !b]
  out := .inr 1
  left_lt := by intro i; fin_cases i <;> simp [earlier]
  right_lt := by intro i; fin_cases i <;> simp [earlier]

def example4 : Objective 4 2 4 :=
  ⟨circuit, ![.inl 3,.inr 0,.inl 0,.inl 2]⟩

def emptyWidth : Objective 4 2 0 := ⟨circuit,Fin.elim0⟩

def query {m : ℕ} (S : Objective 4 2 m) (id : ℕ) : IO Unit := do
  for d in [Mode.minimize,Mode.maximize] do
    for b in [2,4,7] do
      for v in [0,1,3,7,8,12,15,19,64] do
        for i in [0,1,2,5,12] do
          let R := 1 + 1/(b:ℚ)
          let C := S.testAt d R v i
          let mut bits := 0
          for w in [0:16] do
            if C.accept (fun j => w.testBit j.val) then bits := bits+2^w
          let d1 := match d with | .minimize => 0 | .maximize => 1
          IO.println s!"{id} {d1} {b} {v} {i} {threshold d R v i} {bits}"

def main : IO Unit := do
  query example4 4
  query emptyWidth 0
