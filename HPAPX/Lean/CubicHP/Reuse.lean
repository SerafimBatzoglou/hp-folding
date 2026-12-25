module

public import CubicHP.Survival

/-! Global injectivity for comparisons anchored at actual data packet
    starts. The same data occurrence cannot serve two clear returns. -/
@[expose] public section
namespace CubicHP.Graph
open Spell
variable {g M w : ℕ} (G : Graph g) (name : Vertex → Name M w)

def leftName (t : Side) (e : Fin g) :=
  match t with
  | .AB => name (.A (G.ab e).1)
  | .BC => name (.B (G.bc e).1)

def rightName (t : Side) (e : Fin g) :=
  match t with
  | .AB => name (.B (G.ab e).2)
  | .BC => name (.C (G.bc e).2)

def dataStrand (t : Side) (e : Fin g) :=
  data t (G.leftName name t e) (G.rightName name t e)

def dataIndex (t : Side) (e : Fin g) :=
  match t with
  | .AB => e.val
  | .BC => g+e.val

theorem data_at (t : Side) (e : Fin g) :
    (G.strands name)[dataIndex t e]? = some (G.dataStrand name t e) := by
  cases t <;> rw [strands,dataIndex,List.getElem?_append_left (by simp; omega),
    List.getElem?_append_left (by simp only [List.length_append,List.length_ofFn]; omega)]
  · rw [List.getElem?_append_left (by simp),List.getElem?_ofFn,dite_eq_left e.isLt]
    rfl
  · rw [List.getElem?_append_right (by simp),List.length_ofFn,Nat.add_sub_cancel_left,
      List.getElem?_ofFn,dite_eq_left e.isLt]
    rfl

def DataRef (t : Side) (d : Fin g × Fin M) (i : Idx (G.word name)) :=
  Occurs i (dataIndex t d.1) (G.dataStrand name t d.1) (K w*d.2.val)

theorem data_ref_exists (t : Side) (d : Fin g × Fin M) : ∃ i, G.DataRef name t d i := by
  apply occurs_at _ _ (G.data_at name t d.1)
  rw [dataStrand,data_length]
  exact Nat.mul_le_mul_left _ d.2.isLt.le

def UsesStart (f : Fold (G.word name)) (p : Fin g × Fin M) (t : Side) (d : Fin g × Fin M) :=
  ∃ j i, G.Reference name p j ∧ Clear f 1 (f.pos j) ∧
    G.DataRef name t d i ∧ Adj (f.pos i) (f.pos j)

variable {G name} {p q d : Fin g × Fin M} {t : Side} {i : Idx (G.word name)}
  {f : Fold (G.word name)}

theorem DataRef.leaf (a : G.DataRef name t d i) :
    i ∈ leaves g (K w*M) (G.strands name) := by
  obtain ⟨_,_,l,_,x,_⟩ := a
  refine x.roster_iff.mpr ⟨rfl,even_span _ ?_⟩
  intro k h
  have mem : k ∈ (G.dataStrand name t d.1).gates := by
    rw [x.gates]
    exact List.mem_append_left _ h
  have := data_range _ _ _ k mem
  omega

theorem UsesStart.unique (pos : 0 < w) (a : G.UsesStart name f p t d)
    (b : G.UsesStart name f q t d) : p = q := by
  obtain ⟨j,i,r,c,u,adj⟩ := a
  obtain ⟨j',i',r',_,u',adj'⟩ := b
  obtain rfl := Occurs.det u u'
  have out : i ∉ overlap f := fun h => c.single _ h (adj_box (adj_symm adj))
  obtain rfl := owner_unique u.leaf out (mem_owners.mpr ⟨r.hub pos,adj⟩)
    (mem_owners.mpr ⟨r'.hub pos,adj'⟩)
  exact r.unique r'

end CubicHP.Graph
