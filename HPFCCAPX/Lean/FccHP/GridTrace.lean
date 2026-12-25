module

public import FccHP.JointSets
public import FccHP.VisitExact

/-! A nonempty literal word is realized on exactly the specified
finite set of grid visits. Coordinates of the pins are in the routing basis. -/
@[expose] public section
namespace FccHP.Stack.Grid
open Route
variable {G : Grid} {I J : Finset Key} {a b c d : Site} {u v w : Word}
  {q k M : ℕ} {L : Alphabet q k M} {tag : Tag q} {xs ys : List (Tag q)}

def tiles (G : Grid) (I : Finset Key) := I.biUnion (fun k => (G.part k).sites)
def core (G : Grid) (I : Finset Key) := I.biUnion (fun k => (G.part k).black)

def Traced (G : Grid) (I : Finset Key) (a b : Site) (w : Word) :=
  ∃ f : Fold w, f.Pins (cart a) (cart b) ∧ f.occupied = G.tiles I ∧
    f.black = G.core I ∧ ∀ t ∈ I, (G.part t).Present f

theorem tiles_disjoint (G : Grid) (dis : Disjoint I J) : Disjoint (G.tiles I) (G.tiles J) := by
  apply Finset.disjoint_left.mpr
  intro x xi xj
  obtain ⟨i,m,h⟩ := Finset.mem_biUnion.mp xi
  obtain ⟨j,n,e⟩ := Finset.mem_biUnion.mp xj
  have ne : i ≠ j := by rintro rfl; exact Finset.disjoint_left.mp dis m n
  exact Finset.disjoint_left.mp (G.separated ne) h e

namespace Traced

theorem join (p : G.Traced I a b u) (t : G.Traced J c d v)
    (dis : Disjoint I J) (edge : Near b c) :
    G.Traced (I ∪ J) a d (u++v) := by
  obtain ⟨f,pin,occ,black,ok⟩ := p
  obtain ⟨g,pin',occ',black',ok'⟩ := t
  have sep : Disjoint f.occupied g.occupied := by rw [occ,occ']; exact G.tiles_disjoint dis
  obtain ⟨h,ends,left,right,sites,coreEq⟩ := Fold.combine pin pin' edge sep
  refine ⟨h,ends,?_,?_,?_⟩
  · rw [sites,occ,occ']; simp [tiles,Finset.union_biUnion]
  · rw [coreEq,black,black']; simp [core,Finset.union_biUnion]
  · intro i m
    rcases Finset.mem_union.mp m with l|r
    · exact (ok i l).lift left
    · exact (ok' i r).lift right

theorem reverse (p : G.Traced I a b u) : G.Traced I b a u.reverse := by
  obtain ⟨f,pin,occ,black,ok⟩ := p
  obtain ⟨g,pins,m,n⟩ := Fold.reversed pin
  exact ⟨g,pins,(Finset.Subset.antisymm n.sites m.sites).trans occ,
    (Finset.Subset.antisymm n.black m.black).trans black,fun i h => (ok i h).lift m⟩

theorem one {i s t : ℤ} (fit : (G.visit i s t).Fits L tag) :
    G.Traced {(i,s,t)} (G.start i s t) (G.finish i s t) (L.visit tag) := by
  refine ⟨_,fit.ends,?_,?_,?_⟩
  · rw [fit.sites_eq]; simp [tiles,part]
  · rw [fit.black_eq]; simp [core,part]
  · simpa only [Finset.mem_singleton,forall_eq,part] using fit.present

theorem negative {i s t : ℤ} (fit : (G.visit i s t).Fits L tag) :
    G.Traced {(i,s,t)} (G.finish i s t) (G.start i s t) (L.visit tag.flip) := by
  rw [L.visit_flip]
  exact (one fit).reverse

end Traced
end FccHP.Stack.Grid
