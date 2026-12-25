module

public import CubicHP.StackPacketOffsets

/-! Both absolute packet addresses on the complete strand list, from the endpoint-bit programs. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Weave

open NPComplete.CookLevin Slices Spell
variable {U R : Type} {k : U → R} {x : U → Tape} {d : U → Plan}

variable {p : ∀ u, Packet (d u)}

theorem dataPosition (t : Tags k x d) (s : Side) (i : Index k x d p) :
    Count k x (fun u => ((d u).dataAt s (p u)).val) := by
  have n : Count k x (fun u => Graph.dataIndex s (p u).1) := by
    cases s
    · exact i.edge
    · exact t.graph.len.add i.edge
  exact indexFast t.graph.len ((Kcount t).mul t.packets) (strands t) n
    (fun u => (d u).graph.edges.data_at (d u).name s (p u).1) ((Kcount t).mul i.packet)

theorem returnPosition (t : Tags k x d) (i : Index k x d p) :
    Count k x (fun u => ((d u).returnAt (p u)).val) := by
  have v := visitFast (supplyPlanRows t (e := fun u => (p u).1) i.edge) ((Kcount t).mul i.packet)
  have n := ((Count.const k x 2).mul t.graph.len).add i.edge
  exact indexFast t.graph.len ((Kcount t).mul t.packets) (strands t) n
    (fun u => (d u).graph.edges.ac_at (d u).name (p u).1) v

theorem layout (t : Tags k x d) : Slices.Layout k x d where
  toTags := t
  dataPos _ f _ p s src i := dataPosition (t.take f src) s (p := p) i
  returnPos _ f _ p src i := returnPosition (t.take f src) (p := p) i

end CubicHP.Machine.Stack.Weave
