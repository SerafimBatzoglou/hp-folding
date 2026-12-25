module
public import Ratio.Validation
public import Ratio.Connections

/-! Index the column certificate in small files. Appending a copy of the
empty column value in unused slots supplies their proposed scores.
These scores must pass all the same tests as the other entries. -/
@[expose] public section
namespace Ratio.Lanes

structure Cell where
  column : ℕ
  zero : List ℕ
  short : List ℕ
  long : List ℕ

abbrev Directory := ℕ → Cell

def branch (n : ℕ) (l r : Directory) : Directory := fun i =>
  if i < n then l i else r (i-n)

def padded (c : Cell) :=
  if get c.column 0 = 0 then c.column
  else c.column ||| (fill (8192-4442) 174 <<< (10*4442))

def Cell.list (c : Cell) : Flag → List ℕ
  | .zero => c.zero
  | .short => c.short
  | .long => c.long

noncomputable def matrix (d : Directory) : Matrix where
  W := connections
  size := 7227
  column i := padded (d i)
  offers i k := (d i).list k

def Block (D : Matrix) (start len : ℕ) := Pack.Valid D.test (start+·) len

theorem Block.merge {D : Matrix} {start m n : ℕ}
    (h : Block D start m) (g : Block D (start+m) n) : Block D start (m+n) := by
  intro i hi
  by_cases b : i < m
  · exact h i b
  · have t := g (i-m) (by omega)
    change D.test (start + m + (i-m)) = true at t
    rwa [show start + m + (i-m) = start+i by omega] at t

theorem Block.complete {D : Matrix} (h : Block D 0 D.size) :
    Pack.Valid D.test id D.size := fun i hi => by simpa using h i hi

end Ratio.Lanes
