module
public import TriAPX.PatchSize

/-! Positions on the third-sector clock. Row numbers are local
to the patches and the Boolean on an identifier denotes physical
height before placement. The B patch is turned and read backwards. -/
@[expose] public section
namespace TriAPX.Patch

abbrev Id (k : ℕ) := Fin 3 × Fin k

def side (d : Fin 3) (late : Bool) := if d = 1 then late else !late

theorem twice (d : Fin 3) (t : Bool) : side d (side d t) = t := by
  simp [side]; split <;> simp

structure Schedule (k : ℕ) where
  p : ℕ
  a : ℕ
  b : ℕ
  ar : ℕ
  pr : ℕ
  br : ℕ
  s : ℕ
  over : p+(text 2 k).s < a
  out : a+(text 0 k).s < b
  mid : b+(text 1 k).s < ar
  west : ar+(text 0 k).s < pr
  back : pr+(text 2 k).s < br
  stop : br+(text 1 k).s ≤ s

namespace Schedule
variable {k : ℕ} (M : Schedule k)

def start (d : Fin 3) (late : Bool) := if late then ![M.ar,M.br,M.pr] d else ![M.a,M.b,M.p] d
def finish (d : Fin 3) (late : Bool) := M.start d late+(text d k).s

theorem room (d : Fin 3) (t : Bool) : M.finish d t ≤ M.s := by
  have := M.over
  have := M.out
  have := M.mid
  have := M.west
  have := M.back
  have := M.stop
  fin_cases d <;> cases t <;> simp [finish,start] <;> omega

theorem before (d : Fin 3) : M.finish d false < M.start d true := by
  have := M.over
  have := M.out
  have := M.mid
  have := M.west
  have := M.back
  fin_cases d <;> simp [finish,start] <;> omega

theorem separate (d c : Fin 3) (v t : Bool) (ne : d ≠ c ∨ v ≠ t) :
    M.finish d v < M.start c t ∨ M.finish c t < M.start d v := by
  have := M.over
  have := M.out
  have := M.mid
  have := M.west
  have := M.back
  fin_cases d <;> fin_cases c <;> cases v <;> cases t <;>
    simp [finish,start] at ne ⊢ <;> omega

theorem margin (d : Fin 3) (v : Bool) (i : Fin k) :
    0 < ((text d k).facing v).pos i ∧
    ((text d k).facing v).pos i+4*(text d k).tag i+6 < (text d k).s := by
  have p := (line d).tick_pos i
  have f := (line d).fits k i.isLt le_rfl
  unfold Strip.steps at f
  cases v <;> simp only [Triples.facing,ite_true,Bool.false_eq_true,ite_false,
    Triples.mirror,text,Strip.Line.text] <;> omega

end Schedule
end TriAPX.Patch
