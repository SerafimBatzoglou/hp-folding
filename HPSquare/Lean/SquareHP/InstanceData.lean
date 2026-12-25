module

public import SquareHP.TriangleTable

/-! Exact sizes and indexed lookup for a balanced matching list.
    The slot functions are total, including all padding indices. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack
variable {U R : Type} {k : U → R} {x : U → Tape} {g : U → Graphs.Data}

structure Described (k : U → R) (x : U → Tape) (A : U → Rails.Instance) : Prop where
  classes : Count k x (fun u => (A u).s.q)
  rows : Count k x (fun u => (A u).s.m)
  lookup : ∀ (V : Type) (f : V → U) (z : V → Tape) (i : V → ℕ),
    Fast (fun v => k (f v)) z (fun v => x (f v)) → Count (fun v => k (f v)) z i →
      Count (fun v => k (f v)) z (fun v => (A (f v)).X (i v)) ∧
      Count (fun v => k (f v)) z (fun v => (A (f v)).Y (i v)) ∧
      Count (fun v => k (f v)) z (fun v => (A (f v)).Z (i v))

theorem from_graph (t : Graphs.Emits k x g) (p : ∀ u, 0 < (g u).n) :
    Described k x (fun u => Bridge.matching (g u).edges (p u)) := by
  refine ⟨t.len,?_,?_⟩
  · have a := triple_count t
    apply (Count.choose (t.len.le a) a t.len).congr
    intro u
    change (if decide ((g u).n ≤ (Bridge.triangles (g u).edges).length)
      then (Bridge.triangles (g u).edges).length else (g u).n) = max _ _
    simp only [decide_eq_true_eq,max_def]
  intro V f z i src idx
  have d : Graphs.Emits _ _ (fun v => g (f v)) := src.trans (Fast.pull t f)
  have r := table_entry d (fun v => p (f v)) idx
  exact ⟨r.first,r.second.first,r.second.second⟩

def TestsSet (k : U → R) (x : U → Tape) (M : U → Finset ℕ) :=
  ∀ (V : Type) (f : V → U) (z : V → Tape) (i : V → ℕ),
    Fast (fun v => k (f v)) z (fun v => x (f v)) → Count (fun v => k (f v)) z i →
      Fast (fun v => k (f v)) z (fun v => [decide (i v ∈ M (f v))])

theorem TestsSet.take {M : U → Finset ℕ} (m : TestsSet k x M)
    {V : Type} (f : V → U) {z : V → Tape} (a : Fast (fun v => k (f v)) z (fun v => x (f v))) :
    TestsSet (fun v => k (f v)) z (fun v => M (f v)) :=
  fun W h y i src idx => m W (f ∘ h) y i (src.trans (a.pull h)) idx

end SquareHP.Binary.IO
