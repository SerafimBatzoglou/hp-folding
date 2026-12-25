module

public import SquareFold.RowAccess

/-! Single-tape polynomial bounds for the vertices and edges
of the sweep graph, including all universal tests. -/
@[expose] public section
namespace SquareFold.Sweep.Time
open SquareHP CubicHP.Machine CubicHP.Machine.Stack

variable {U R : Type} {k : U → R} {x : U → Tape}
  {w : U → Word} {a b : ∀ u, Row (w u)} {z : U → ℕ}

structure ReadRow (k : U → R) (x : U → Tape) (w : U → Word) (a : ∀ u, Row (w u)) : Prop where
  len : Count k x (fun u => (w u).length)
  get : ∀ (W : Type) (g : W → U) (y : W → Tape) (i : ∀ v, Idx (w (g v))),
    Fast (fun v => k (g v)) y (fun v => x (g v)) →
    Count (fun v => k (g v)) y (fun v => (i v).val) →
    Access (fun v => k (g v)) y (fun v => a (g v) (i v))

theorem row (n : Count k x (fun u => (w u).length)) (d : Count k x z) (K : ℕ) :
    ReadRow k x w (fun u => Code.row (w u) K (z u)) := by
  refine ⟨n,?_⟩
  intro W g y i src idx
  exact access (w := w ∘ g) (z := z ∘ g) (src.trans (n.pull g)) idx (src.trans (d.pull g)) K

theorem consecutive {i j : ∀ u, Idx (w u)}
    (l : Count k x (fun u => (i u).val)) (r : Count k x (fun u => (j u).val)) :
    Check k x (fun u => Consecutive (i u) (j u)) :=
  (Check.eq l.succ r).either (Check.eq r.succ l)

namespace ReadRow

theorem proper (d : ReadRow k x w a) : Fast k x (fun u => [good (a u)]) := by
  unfold good
  refine Fast.andBits (Fast.andBits (Fast.andBits ?_ ?_) ?_) ?_
  · apply Fast.allFin d.len
    intro W g y i src idx
    have p := d.get W g y i src idx
    exact (p.below.imp p.here.neg).out
  · apply Fast.allPairs d.len
    intro W g y i j src l r
    have p := d.get W g y i src l
    have q := d.get W g y j src r
    have eq : Check (fun v => k (g v)) y (fun v => i v = j v) :=
      (Check.eq l r).change (fun _ => Fin.ext_iff.symm)
    exact (p.here.imp (q.here.imp ((Check.eq p.col q.col).imp eq))).out
  · apply Fast.allPairs d.len
    intro W g y i j src l r
    have p := d.get W g y i src l
    have q := d.get W g y j src r
    exact ((consecutive (w := w ∘ g) (i := i) (j := j) l r).imp
      (p.below.imp (q.below.either q.here))).out
  apply Fast.allPairs d.len
  intro W g y i j src l r
  have p := d.get W g y i src l
  have q := d.get W g y j src r
  have horiz := (Check.eq p.col.succ q.col).either (Check.eq q.col.succ p.col)
  exact ((consecutive (w := w ∘ g) (i := i) (j := j) l r).imp
    (p.here.imp (q.here.imp horiz))).out

theorem step (d : ReadRow k x w a) (e : ReadRow k x w b) :
    Fast k x (fun u => [linked (a u) (b u)]) := by
  unfold linked
  refine Fast.andBits ?_ ?_
  · apply Fast.allFin d.len
    intro W g y i src idx
    have p := d.get W g y i src idx
    have q := e.get W g y i src idx
    exact (q.below.same (p.below.either p.here)).out
  apply Fast.allPairs d.len
  intro W g y i j src l r
  have p := d.get W g y i src l
  have q := e.get W g y j src r
  exact ((consecutive (w := w ∘ g) (i := i) (j := j) l r).imp
    (p.here.imp (q.here.imp (Check.eq p.col q.col)))).out

theorem start (d : ReadRow k x w a) :
    Fast k x (fun u => [good (a u) &&
      decide (∀ i, ¬(a u i).below ∧ ¬(a u i).here)]) := by
  refine d.proper.andBits ?_
  apply Fast.allFin d.len
  intro W g y i src idx
  have p := d.get W g y i src idx
  exact (p.below.neg.both p.here.neg).out

theorem finish (d : ReadRow k x w a) :
    Fast k x (fun u => [decide (∀ i, (a u i).below)]) := by
  apply Fast.allFin d.len
  intro W g y i src idx
  exact (d.get W g y i src idx).below.out

end ReadRow
end SquareFold.Sweep.Time
