module

public import CubicHP.StackReadMoves

/-! Unsigned bit accesses give signed prefix sums with exactly the positions of the parsed walk. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Walks

variable {U R : Type} {k : U → R} {x : U → Tape}

open Direction Clause BinarySource
variable {y : U → Candidate} {i n : U → ℕ}

variable {w : U → Word} {j : ∀ u, Idx (w u)}

def point (s : Word) (v : Candidate) := coords s (steps v (s.length-1))

theorem prefix_eq (s : Word) (v : Candidate) (e : Idx s) :
    point s v e = ∑ t : Fin e.val, (stepAt v t.val).getD 0 := by
  have l : e.val ≤ s.length-1 := Nat.le_sub_one_of_lt e.isLt
  have a : (steps v (s.length-1)).take e.val = steps v e.val := by
    apply List.ext_getElem
    · simp only [List.length_take,steps,List.length_ofFn,min_eq_left l]
    · intro i h g
      simp only [List.getElem_take,steps,List.getElem_ofFn]
  rw [point,coords,Direction.coordinate,a,steps,List.sum_ofFn]

theorem point_at (a : Fast k x (fun u => binary (y u)))
    (b : Count k x (fun u => (j u).val)) :
    Position k x (fun u => point (w u) (y u) (j u)) := by
  simp only [prefix_eq]
  apply Position.sum b
  intro W f z t src idx
  exact Position.of_select ((direction (y := fun v => y (f v))
    (src.trans (a.pull f)) idx).map fun q => q.getD 0)

end CubicHP.Machine.Stack.Walks
