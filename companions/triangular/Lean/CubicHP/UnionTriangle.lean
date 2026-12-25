module

public import CubicHP.UnionDegree

/-! Every triangle of the union is the lift of a triangle in one
    component. The reverse direction preserves all three equalities. -/
@[expose] public section
namespace CubicHP.Threshold.Bundle
variable {I : Type} {n : I → ℕ} {g : ℕ} (B : Bundle I n g)

def lift (i : I) (t : EdgeTriple (n i)) : EdgeTriple g :=
  (B.edge i t.1,B.edge i t.2.1,B.edge i t.2.2)

theorem lift_inj (i : I) : Function.Injective (B.lift i) := by
  intro t s e
  simp only [lift,Prod.mk.injEq] at e
  exact Prod.ext (B.edge_inj i e.1) (Prod.ext (B.edge_inj i e.2.1) (B.edge_inj i e.2.2))

theorem local_triangle (i : I) (t : EdgeTriple (n i)) :
    B.union.triangle (B.lift i t) ↔ (B.graph i).triangle t := by
  simp only [Graph.triangle,lift,union,ends_edge,mark,Nat.pair_eq_pair,true_and]

theorem locate {t : EdgeTriple g} (a : B.union.triangle t) :
    ∃ i s, B.lift i s = t := by
  obtain ⟨x,y,z⟩ := t
  obtain ⟨i,e,rfl⟩ := B.every x
  obtain ⟨j,d,rfl⟩ := B.every y
  obtain ⟨k,c,rfl⟩ := B.every z
  simp only [Graph.triangle,union,ends_edge] at a
  obtain rfl := (B.marked a.1).1
  obtain rfl := (B.marked a.2.1).1
  exact ⟨_,(e,d,c),rfl⟩

def restrict (p : Finset (EdgeTriple g)) (i : I) :=
  Finset.univ.filter (fun t : EdgeTriple (n i) => B.lift i t ∈ p)

theorem mem_restrict {p : Finset (EdgeTriple g)} {i : I} {t : EdgeTriple (n i)} :
    t ∈ B.restrict p i ↔ B.lift i t ∈ p := by simp [restrict]

theorem local_packing {p : Finset (EdgeTriple g)} (h : B.union.Packing p) (i : I) :
    (B.graph i).Packing (B.restrict p i) := by
  constructor
  · exact fun t ht => (B.local_triangle i t).mp (h.valid _ ((B.mem_restrict).mp ht))
  · exact fun _ a _ b e => B.lift_inj i (h.ac (B.mem_restrict.mp a) (B.mem_restrict.mp b)
      (congrArg (B.edge i) e))
  · exact fun _ a _ b e => B.lift_inj i (h.ab (B.mem_restrict.mp a) (B.mem_restrict.mp b)
      (congrArg (B.edge i) e))
  · exact fun _ a _ b e => B.lift_inj i (h.bc (B.mem_restrict.mp a) (B.mem_restrict.mp b)
      (congrArg (B.edge i) e))

end CubicHP.Threshold.Bundle
