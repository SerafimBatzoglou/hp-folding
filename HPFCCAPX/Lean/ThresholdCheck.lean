import FccHP.ThresholdMain

/-! Use a small target ladder to exercise the actual rational converter, and explicit source candidates. -/
open FccHP.Threshold

def dest : Ladder where
  edge
    | 0 => 1/2
    | i+1 => small (2*i+2)
  pos
    | 0 => by change (0:ℚ) < 1/2; norm_num
    | i+1 => small_pos _
  down := by
    apply strictAnti_nat_of_succ_lt
    intro i
    cases i with
    | zero => exact small_anti (show 1 < 2*0+2 by decide)
    | succ i => exact small_anti (show 2*i+2 < 2*(i+1)+2 by omega)
  bound i := small_anti.antitone (show i ≤ 2*i+2 by omega)

def task (b : Bool) (v : ℕ) : Problem ℕ where
  mode := if b then .maximize else .minimize
  valid x := decide (x = v ∨ x < 1000)
  value x := x
  initial := v
  ok := by simp

def main : IO Unit := do
  let s := src 4 (by decide)
  for a in [1:71] do
    for b in [1,2,3,4,5,7,8,16,31,32,64,127,128] do
      let r : ℚ := a / (b:ℚ)
      let p := s.convert dest r
      let q := dest.convert s p
      IO.println s!"R {a} {b} {p.num} {p.den} {q.num} {q.den}"
  for d in [false,true] do
    for v in [0,1,3,5,17,39] do
      let P := task d v
      for a in [0:40] do
        let xs := [none,some a,some 1001,some (39-a)]
        let y := xs.foldl P.select P.initial
        let mut mask := 0
        for i in [0:14] do
          if P.check (5/4) i a then mask := mask + 2^i
        IO.println s!"S {d.toNat} {v} {a} {y} {mask}"
