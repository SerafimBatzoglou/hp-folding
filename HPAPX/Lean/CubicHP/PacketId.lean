module

public import CubicHP.ReturnScan

/-! Explicit absolute packet indices, computed from the encoder by
    list operations and arithmetic alone. -/
@[expose] public section
namespace CubicHP
open Spell
variable {g m n i : ℕ} {ss : List Strand} {s : Strand}

def middleId (g m : ℕ) (a : ss[n]? = some s) (bound : i ≤ s.gates.length) :
    Idx (word g m ss) :=
  ⟨baseOf (origin g m ss n s) s.gates i + 2,by
    obtain ⟨j,h⟩ := occurs_at g m a bound
    rw [← h.coord]
    exact j.isLt⟩

theorem middleId_occurs (g m : ℕ) (a : ss[n]? = some s) (bound : i ≤ s.gates.length) :
    Occurs (middleId g m a bound) n s i := by
  obtain ⟨j,h⟩ := occurs_at g m a bound
  have eq : j = middleId g m a bound := Fin.ext h.coord
  exact eq ▸ h

namespace Graph
variable {g M w : ℕ} (G : Graph g) (name : Vertex → Name M w) (pos : 0 < w)
  (p : Fin g × Fin M)

theorem visits (pos : 0 < w) (p : Fin g × Fin M) :
    ∃ z : G.SupplyRow name p.1, z.level = K w*p.2.val ∧
      z.first = firstVisit (G.plan name p.1) (K w*p.2.val) ∧
      z.back = returnVisit (G.plan name p.1) (K w*p.2.val) := by
  have lay : Layout (2*K w) (G.plan name p.1) (G.acStrand name p.1).gates :=
    supply_layout _ _ pos
  apply lay.indices
  rw [plan,supplyPlan,schedule_length]
  exact Nat.mul_le_mul_left _ p.2.isLt.le

def firstId (pos : 0 < w) (p : Fin g × Fin M) : Idx (G.word name) :=
  middleId g (K w*M) (G.ac_at name p.1) (i := firstVisit (G.plan name p.1) (K w*p.2.val))
    (by
      obtain ⟨z,_,a,_⟩ := G.visits name pos p
      rw [← a]
      exact z.order.1.le.trans (z.order.2.1.le.trans z.order.2.2))

def returnId (pos : 0 < w) (p : Fin g × Fin M) : Idx (G.word name) :=
  middleId g (K w*M) (G.ac_at name p.1) (i := returnVisit (G.plan name p.1) (K w*p.2.val))
    (by
      obtain ⟨z,_,_,b⟩ := G.visits name pos p
      rw [← b]
      exact z.order.2.1.le.trans z.order.2.2)

def dataId (side : Side) (p : Fin g × Fin M) : Idx (G.word name) :=
  middleId g (K w*M) (G.data_at name side p.1) (i := K w*p.2.val)
    (by rw [dataStrand,data_length]; exact Nat.mul_le_mul_left _ p.2.isLt.le)

theorem firstId_occurs (pos : 0 < w) (p : Fin g × Fin M) :
    Occurs (G.firstId name pos p) (2*g+p.1.val) (G.acStrand name p.1)
      (firstVisit (G.plan name p.1) (K w*p.2.val)) := by
  unfold firstId
  exact middleId_occurs ..

theorem returnId_occurs (pos : 0 < w) (p : Fin g × Fin M) :
    Occurs (G.returnId name pos p) (2*g+p.1.val) (G.acStrand name p.1)
      (returnVisit (G.plan name p.1) (K w*p.2.val)) := by
  unfold returnId
  exact middleId_occurs ..

theorem dataId_ref (side : Side) (p : Fin g × Fin M) :
    G.DataRef name side p (G.dataId name side p) := by
  unfold dataId
  exact middleId_occurs ..

theorem returnId_ref (pos : 0 < w) (p : Fin g × Fin M) :
    G.Reference name p (G.returnId name pos p) := by
  obtain ⟨z,e,_,b⟩ := G.visits name pos p
  exact ⟨z,e,by rw [b]; exact G.returnId_occurs name pos p⟩

variable {G name p} {j : Idx (G.word name)}

theorem Reference.id (h : G.Reference name p j) (pos : 0 < w) : j = G.returnId name pos p := by
  obtain ⟨z,level,occ⟩ := h
  have a := (z.canonical (supply_layout _ _ pos)).2
  rw [level] at a
  rw [a] at occ
  exact occ.det (G.returnId_occurs name pos p)

theorem DataRef.id {side : Side} (h : G.DataRef name side p j) : j = G.dataId name side p :=
  Occurs.det h (G.dataId_ref name side p)

end Graph
end CubicHP
