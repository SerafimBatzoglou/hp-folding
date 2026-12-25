module

public import SquareFold.RowBack

/-! Uniform polynomial-time extraction of individual lattice sites. -/
@[expose] public section
namespace SquareFold.Sweep.Time
open SquareHP CubicHP.Machine CubicHP.Machine.Stack

def point (w : Word) (K : ℕ) := extract (Code.rows w K (Code.search w K)) (side w)

theorem point_bound (w : Word) (K : ℕ) (i : Idx w) : (point w K i).2 < side w := by
  obtain ⟨p,h,_⟩ := (Code.search_best w K).1.sound
  rw [point,h.extract_eq]
  exact (h.band i).2

variable {U R : Type} {k : U → R} {x : U → Tape} {w : U → Word} {i : ∀ u, Idx (w u)}

theorem ordinate (bits : Fast k x (fun u => input (w u))) (K : ℕ)
    (idx : Count k x (fun u => (i u).val)) :
    Count k x (fun u => (point (w u) K (i u)).2) := by
  let f := fun u y => if (Code.rows (w u) K (Code.search (w u) K) y (i u)).here then y else 0
  have table : Counts k x (fun u (j : Fin (side (w u))) => f u j.val) := by
    apply Table.ofFn (extent (inputSize bits))
    intro V g z j src num
    have d := trace_row (w := w ∘ g) (src.trans (bits.pull g)) K num
      (fun v => (j v).isLt.le)
    have v := d.get V id z (fun t => i (g t)) (Fast.refl _ _) (src.trans (idx.pull g))
    exact v.here.choose num (Count.const _ _ 0)
  exact table.sum.congr fun u => Fin.sum_univ_eq_sum_range (f u) (side (w u))

theorem abscissa (bits : Fast k x (fun u => input (w u))) (K : ℕ)
    (idx : Count k x (fun u => (i u).val)) :
    Count k x (fun u => (point (w u) K (i u)).1) := by
  have d := trace_row bits K (ordinate (i := i) bits K idx)
    (fun u => (point_bound _ _ _).le)
  exact (d.get U id x i (Fast.refl _ _) idx).col

end SquareFold.Sweep.Time
