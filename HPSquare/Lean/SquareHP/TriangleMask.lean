module

public import SquareHP.InstanceData

/-! Convert the selected list indices to a membership vector in
    the exact union-graph order, ignoring all padding indices. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify
open Rails.TripleList

theorem real_iff {n : ℕ} (L : List (Triple n)) (p : 0 < n) (M : Finset ℕ) (e : Triple n) :
    e ∈ unpack L p M ↔ ∃ j : Fin L.length, j.val ∈ M ∧ entry L p j.val = e := by
  constructor
  · intro h
    obtain ⟨i,a,b⟩ := Finset.mem_image.mp h
    obtain ⟨v,l⟩ := Finset.mem_filter.mp a
    exact ⟨⟨i,l⟩,v,b⟩
  rintro ⟨j,h,e⟩
  exact Finset.mem_image.mpr ⟨j.val,Finset.mem_filter.mpr ⟨h,j.isLt⟩,e⟩

variable {U R : Type} {k : U → R} {x : U → Tape} {g : U → Graphs.Data}
  {M : U → Finset ℕ} {e : ∀ u, CubicHP.EdgeTriple (g u).n}

theorem row_matches (t : Graphs.Emits k x g) (p : ∀ u, 0 < (g u).n)
    (m : TestsSet k x M) {i : U → ℕ} (idx : Count k x i)
    (a : Count k x (fun u => (e u).1.val)) (b : Count k x (fun u => (e u).2.1.val))
    (c : Count k x (fun u => (e u).2.2.val)) :
    Fast k x (fun u => [decide (i u ∈ M u ∧
      entry (Bridge.triangles (g u).edges) (p u) (i u) = e u)]) := by
  have d := from_graph t p
  obtain ⟨h,j,l⟩ := d.lookup U id x i (Fast.refl k x) idx
  have sel := m U id x i (Fast.refl k x) idx
  apply (sel.andBits ((h.eq a).andBits ((j.eq b).andBits (l.eq c)))).congr
  intro u
  simp only [List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,Prod.ext_iff,Fin.ext_iff]
  rfl

theorem mask_test (t : Graphs.Emits k x g) (p : ∀ u, 0 < (g u).n)
    (m : TestsSet k x M)
    (a : Count k x (fun u => (e u).1.val)) (b : Count k x (fun u => (e u).2.1.val))
    (c : Count k x (fun u => (e u).2.2.val)) :
    Fast k x (fun u => [decide (e u ∈ unpack (Bridge.triangles (g u).edges) (p u) (M u))]) := by
  let L (u : U) := Bridge.triangles (g u).edges
  have h := Fast.someIndex (k := k) (x := x) (fun u => Numbering.fin (L u).length)
    (fun u j => j.val ∈ M u ∧ entry (L u) (p u) j.val = e u) (triple_count t)
  refine Fast.congr (h ?_) ?_
  · intro W f z j src idx
    have d : Graphs.Emits _ _ (fun w => g (f w)) := src.trans (Fast.pull t f)
    exact row_matches (e := fun w => e (f w)) (i := fun w => (j w).val) d (fun w => p (f w))
      (m.take f src) idx (src.trans (a.pull f)) (src.trans (b.pull f)) (src.trans (c.pull f))
  intro u
  simp only [List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,real_iff,L]

theorem tabulate (t : Graphs.Emits k x g) (p : ∀ u, 0 < (g u).n)
    (m : TestsSet k x M) : Fast k x (fun u =>
      Graphs.triangles (unpack (Bridge.triangles (g u).edges) (p u) (M u))) := by
  apply Fast.tabulateSet (v := fun u => Graphs.order (g u).n)
    (s := fun u => unpack (Bridge.triangles (g u).edges) (p u) (M u))
    (t.len.mul (t.len.mul t.len))
  intro W f z j src idx
  have d : Graphs.Emits _ _ (fun w => g (f w)) := src.trans (Fast.pull t f)
  obtain ⟨a,b,c⟩ := Graphs.split (e := j) d.len idx
  exact mask_test (e := j) d (fun w => p (f w)) (m.take f src) a b c

end SquareHP.Binary.IO
