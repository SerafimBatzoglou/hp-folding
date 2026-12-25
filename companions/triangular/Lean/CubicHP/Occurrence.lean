module

public import CubicHP.RowAddress
public import CubicHP.FiveLane

/-! Occurrence numbers in the strand list and gate list, and the
    corresponding absolute middle H in the one binary word. -/
@[expose] public section
namespace CubicHP
namespace Spell
variable {g m n i n' i' : ℕ} {ss : List Strand} {s t : Strand}
  {j k : Idx (word g m ss)}

def Occurs (j : Idx (word g m ss)) (n : ℕ) (s : Strand) (i : ℕ) :=
  ∃ pre post l r, Address g m ss j.val pre s post l r ∧ pre.length = n ∧ l.length = i

theorem occurs_at (g m : ℕ) (a : ss[n]? = some s) (hi : i ≤ s.gates.length) :
    ∃ j : Idx (word g m ss), Occurs j n s i := by
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp a
  have split := (List.take_append_drop n ss).symm
  rw [List.drop_eq_getElem_cons lt,e] at split
  have u : Address g m ss (offset g m (ss.take n) s + span (s.gates.take i) + 2)
      (ss.take n) s (ss.drop (n+1)) (s.gates.take i) (s.gates.drop i) :=
    ⟨split,(List.take_append_drop ..).symm,rfl⟩
  obtain ⟨j,eq,_⟩ := u.middle
  exact ⟨j,_,_,_,_,⟨split,u.gates,eq⟩,List.length_take_of_le lt.le,List.length_take_of_le hi⟩

theorem Occurs.middle (a : Occurs j n s i) : Middle j := by
  obtain ⟨_,_,_,_,b,_⟩ := a
  obtain ⟨k,eq,mid⟩ := b.middle
  exact Fin.ext eq ▸ mid

theorem Occurs.unique (a : Occurs j n s i) (b : Occurs j n' t i') :
    n = n' ∧ s = t ∧ i = i' := by
  obtain ⟨_,_,_,_,x,rfl,rfl⟩ := a
  obtain ⟨_,_,_,_,y,rfl,rfl⟩ := b
  obtain ⟨p,e,_,l,_⟩ := x.unique y
  exact ⟨congrArg _ p,e,congrArg _ l⟩

theorem Occurs.det (a : Occurs j n s i) (b : Occurs k n t i) : j = k := by
  obtain ⟨_,_,_,_,x,h,l⟩ := a
  obtain ⟨_,_,_,_,y,h',l'⟩ := b
  obtain ⟨rfl,e⟩ := List.append_inj (x.strand.symm.trans y.strand) (h.trans h'.symm)
  obtain ⟨rfl,_⟩ := List.cons.inj e
  obtain ⟨rfl,_⟩ := List.append_inj (x.gates.symm.trans y.gates) (l.trans l'.symm)
  exact Fin.ext (x.index.trans y.index.symm)

theorem Occurs.hub {B : ℕ} (a : Occurs j n s i) (h : Roles B ss) (hit : ReturnAt B s i) :
    j ∈ hubs g m ss := by
  obtain ⟨_,_,_,_,x,_,rfl⟩ := a
  exact x.roster_iff.mpr ((h.returns (by rw [x.strand]; simp) x.gates).mp hit)

end Spell
namespace Graph
variable {M w g : ℕ} (G : Graph g) (name : Vertex → Name M w) (e : Fin g)

def acLeft := name (.A (G.ac e).1)
def acRight := name (.C (G.ac e).2)
def acStrand := supply (G.acLeft name e) (G.acRight name e)
def plan := supplyPlan (G.acLeft name e) (G.acRight name e)

theorem ac_at : (G.strands name)[2*g+e.val]? = some (G.acStrand name e) := by
  rw [strands,List.getElem?_append_left (by simp; omega),
    List.getElem?_append_right (by simp; omega),List.length_append,List.length_ofFn,
    List.length_ofFn,show 2*g+e.val-(g+g) = e.val by omega,
    List.getElem?_ofFn,dite_eq_left e.isLt]
  rfl

end Graph
end CubicHP
