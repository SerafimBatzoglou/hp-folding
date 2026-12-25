module
public import TriAPX.SumTime

/-! Numerical programs for each of the three patch texts, in either
direction of traversal. -/
@[expose] public section
namespace TriAPX.Program.Rows
open CubicHP.Machine CubicHP.Machine.Stack Patch Finset

variable {U R : Type} {k : U → R} {x : U → Tape} {n i : U → ℕ} (d : Fin 3)

theorem labels (h : Count k x i) :
    Count k x (fun u => (Patch.line d).label (i u)) :=
  ((Count.const _ _ (Patch.base d)).add (h.modulo (.const _ _ 8) (fun _ => by decide))).succ

theorem horizontal (h : Count k x n) : Signed k x (fun u => c d (n u)) := by
  have e (j : ℕ) : (∑ i ∈ range j, ((10 : ℤ)+(Patch.line d).width i)) = c d j := by
    induction j with
    | zero => simp [c,Strip.Line.x]
    | succ j ih =>
      rw [sum_range_succ,ih]
      simp only [c,Strip.Line.x,Patch.line]
      omega
  refine (Signed.prefix h (fun _ i => (10 : ℤ)+(Patch.line d).width i) ?_).congr (fun _ => e _)
  intro W f z j src idx
  exact (Signed.const _ _ 10).add (((Signed.const _ _ 2).mul
    (Signed.nat (labels d idx))).add (.const _ _ 4))

theorem span (h : Count k x n) : Signed k x (fun u => (Patch.line d).time (n u)) :=
  (((Signed.const _ _ 2).mul (horizontal d h)).sub
    ((Signed.const _ _ 10).mul (Signed.nat h))).congr fun u => (dimensions d (n u)).2.2.symm

theorem stop (h : Count k x n) : Count k x (fun u => (text d (n u)).s) := (span d h).pos

theorem position {j : ∀ u, Fin (n u)} (h : Count k x n)
    (idx : Count k x (fun u => (j u).val)) (b : Bool) :
    Count k x (fun u => ((text d (n u)).facing b).pos (j u)) := by
  have a := ((span d idx).add (.const _ _ 10)).pos.succ
  cases b
  · exact a
  exact (stop d h).sub ((a.add ((Count.const _ _ 4).mul (labels d idx))).add (.const _ _ 6))

end TriAPX.Program.Rows
