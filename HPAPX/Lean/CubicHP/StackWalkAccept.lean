module

public import CubicHP.StackWalkValidity

/-! A polynomial-time machine for the complete unrestricted walk validity test. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Walks

variable {U R : Type} {k : U → R} {x : U → Tape}

open Direction Clause BinarySource
variable {y : U → Candidate} {i n : U → ℕ}

variable {w : U → Word} {j : ∀ u, Idx (w u)}

theorem implies {p q : U → Prop} [DecidablePred p] [DecidablePred q]
    (a : Fast k x (fun u => [decide (p u)]))
    (b : Fast k x (fun u => [decide (q u)])) :
    Fast k x (fun u => [decide (p u → q u)]) := by
  apply (a.guard b (.const _ _ [true])).congr
  intro u
  by_cases h : p u <;> simp [h]

theorem distinct (a : Fast k x (fun u => binary (y u)))
    (b : Count k x (fun u => (w u).length)) :
    Fast k x (fun u => [decide (∀ i j,
      point (w u) (y u) i = point (w u) (y u) j → i = j)]) := by
  apply Fast.allPairs b (fun u i j => point (w u) (y u) i = point (w u) (y u) j → i = j)
  intro W f z i j src idx num
  have c := src.trans (a.pull f)
  apply implies
  · exact (point_at (w := fun v => w (f v)) (j := i) c idx).eq
      (point_at (w := fun v => w (f v)) (j := j) c num)
  · exact (idx.eq num).congr fun _ => by simp [Fin.val_inj]

theorem unit (a : Fast k x (fun u => binary (y u)))
    (b : Count k x (fun u => (w u).length)) :
    Fast k x (fun u => [decide (∀ i j : Idx (w u),
      i.val+1 = j.val → Adj (point (w u) (y u) i) (point (w u) (y u) j))]) := by
  apply Fast.allPairs b (fun u i j => i.val+1 = j.val →
    Adj (point (w u) (y u) i) (point (w u) (y u) j))
  intro W f z i j src idx num
  have c := src.trans (a.pull f)
  exact implies (idx.succ.eq num)
    ((point_at (w := fun v => w (f v)) (j := i) c idx).adj
      (point_at (w := fun v => w (f v)) (j := j) c num))

theorem validate (a : Fast k x (fun u => binary (y u)))
    (b : Count k x (fun u => (w u).length)) :
    Fast k x (fun u => [(Direction.decode (w u) (y u)).isSome]) := by
  apply ((legal a b.pred).andBits
    ((distinct (w := w) a b).andBits (unit (w := w) a b))).congr
  intro u
  simp only [List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,valid_iff,ok]

end CubicHP.Machine.Stack.Walks
