module

public import CubicHP.StackSupplyPasses

/-! Compile data, supply and idle strands in the order used by the HP word. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Weave

open NPComplete.CookLevin Slices Spell
variable {U R : Type} {k : U → R} {x : U → Tape} {d : U → Plan}

def strand (s : Strand) := pairBits [s.white] (widths s.gates)

theorem dataRows {l : U → List Gate} (h : logical k x l) :
    Series k x (fun u => (l u).map (fun a => if a.hit then 4 else a.width)) := by
  simp only [Series,List.map_map,Function.comp_def]
  apply Table.change h
  intro W f z a p
  exact Count.choose p.first (.const _ _ 4) p.second

theorem dataStrands (t : Tags k x d) (s : Side) :
    Table k x (fun u => List.ofFn fun e =>
      strand ((d u).graph.edges.dataStrand (d u).name s e)) := by
  apply Table.ofFn t.graph.len
  intro W f z e src idx
  have a := active (t.take f src) (e := e) idx (some s) (fun l r => dataHit ⟨s,l,r⟩)
  cases s <;> exact (Fast.const _ _ [false]).pair (dataRows a)

theorem supplyStrands (t : Tags k x d) :
    Table k x (fun u => List.ofFn fun e =>
      strand ((d u).graph.edges.acStrand (d u).name e)) := by
  apply Table.ofFn t.graph.len
  intro W f z e src idx
  have a := supplyPlanRows (t.take f src) (e := e) idx
  exact (Fast.const _ _ [false]).pair (supplyRows a (fun _ _ m => gate_width m))

theorem idleStrand (t : Tags k x d) :
    Fast k x (fun u => strand (idle (d u).M (d u).w)) := by
  have h := gates t.packets t.width (fun _ _ _ _ => false)
    (fun _ _ _ _ _ _ _ _ => .const _ _ (fun _ => false))
  have r := Table.change h (fun a => unary a.width) (fun _ _ _ _ p => p.second)
  apply ((Fast.const k x [true]).pair r).congr
  intro u
  simp only [strand,idle,widths,List.map_map,Function.comp_def]

def rows (d : Plan) := d.graph.edges.strands d.name

theorem strands (t : Tags k x d) :
    Table k x (fun u => (rows (d u)).map strand) := by
  have b := Table.ofFn (y := fun u _ => strand (idle (d u).M (d u).w))
    ((Count.const k x 3).mul t.graph.len)
    (fun _ f _ _ src _ => src.trans ((idleStrand t).pull f))
  apply ((((dataStrands t .AB).append (dataStrands t .BC)).append (supplyStrands t)).append b).congr
  intro u
  simp only [rows,Graph.strands,List.map_append,List.map_ofFn,List.ofFn_const,
    List.map_replicate,Function.comp_def]
  rfl

end CubicHP.Machine.Stack.Weave
