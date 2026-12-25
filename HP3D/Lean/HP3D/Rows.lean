module

public import HP3D.Compile
meta import HP3D.Compile
import Mathlib.Tactic.Eval

/-! eval% proposes concrete data. Each block is proved correct by
kernel reduction against the coordinate specification. -/
@[expose] public section
namespace HP3D.Mask
open FccHP Upper

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2000000

def rows0 : List Row := eval% (group 0).map row
private theorem table0 : rows0 = (group 0).map row := by decide +kernel

def rows1 : List Row := eval% (group 1).map row
private theorem table1 : rows1 = (group 1).map row := by decide +kernel

def rows2 : List Row := eval% (group 2).map row
private theorem table2 : rows2 = (group 2).map row := by decide +kernel

def rows3 : List Row := eval% (group 3).map row
private theorem table3 : rows3 = (group 3).map row := by decide +kernel

def rows4 : List Row := eval% (group 4).map row
private theorem table4 : rows4 = (group 4).map row := by decide +kernel

def rows5 : List Row := eval% (group 5).map row
private theorem table5 : rows5 = (group 5).map row := by decide +kernel

def rows6 : List Row := eval% (group 6).map row
private theorem table6 : rows6 = (group 6).map row := by decide +kernel

def rows7 : List Row := eval% (group 7).map row
private theorem table7 : rows7 = (group 7).map row := by decide +kernel

def rows := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7

theorem rows_spec : rows = triples.map row := by
  have e : triples = group 0 ++ group 1 ++ group 2 ++ group 3 ++ group 4 ++ group 5 ++ group 6 ++ group 7 := by decide +kernel
  rw [e,rows,table0,table1,table2,table3,table4,table5,table6,table7]
  simp only [List.map_append]

def gain (o : ℕ) := 19*count o + (rows.map (merit · o)).sum
def rebate (o : ℕ) := 11*(rows.map fun r => if o == r.2.1 then 1 else 0).sum

theorem gain_spec (o : ℕ) : gain o = plus o := (plus_of_rows rows rows_spec o).symm
theorem rebate_spec (o : ℕ) : rebate o = minus o := (minus_of_rows rows rows_spec o).symm

end HP3D.Mask
