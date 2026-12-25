module

public import SquareHP.TriangleRows

/-! Nested enumeration produces the matching table in exactly the
    order used by the geometric realization. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack NPComplete.CookLevin
variable {U R : Type} {k : U → R} {x : U → Tape} {g : U → Graphs.Data}

theorem enumerate (t : Graphs.Emits k x g) :
    Table k x (fun u => (Bridge.triangles (g u).edges).map record) := by
  simp only [order]
  apply Table.blocks t.len
  intro W f z a src i
  have d : Graphs.Emits _ _ (fun w => g (f w)) := src.trans (Fast.pull t f)
  apply Table.blocks d.len
  intro V h y b base j
  have e : Graphs.Emits _ _ (fun v => g (f (h v))) := base.trans (Fast.pull d h)
  apply Table.blocks e.len
  intro Y l p c prev m
  have v : Graphs.Emits _ _ (fun u => g (f (h (l u)))) := prev.trans (Fast.pull e l)
  exact row_output (e := fun u => (a (h (l u)),b (l u),c u)) v
    (prev.trans ((base.trans (i.pull h)).pull l)) (prev.trans (j.pull l)) m

theorem triple_count (t : Graphs.Emits k x g) :
    Count k x (fun u => (Bridge.triangles (g u).edges).length) :=
  (enumerate t).len.congr fun _ => List.length_map _

open Rails.TripleList

theorem table_entry {j : U → ℕ} (t : Graphs.Emits k x g) (p : ∀ u, 0 < (g u).n)
    (i : Count k x j) :
    Fast k x (fun u => record (entry (Bridge.triangles (g u).edges) (p u) (j u))) := by
  have valid := i.succ.le (triple_count t)
  have v := (enumerate t).read i
  have z : Fast k x (fun u => record (pad (p u))) :=
    Fast.const _ _ (pairBits (unary 0) (pairBits (unary 0) (unary 0)))
  apply (valid.guard v z).congr
  intro u
  by_cases h : j u < (Bridge.triangles (g u).edges).length
  · simp [h,get _ (p u) h]
  simp [h,beyond _ (p u) (le_of_not_gt h)]

end SquareHP.Binary.IO
