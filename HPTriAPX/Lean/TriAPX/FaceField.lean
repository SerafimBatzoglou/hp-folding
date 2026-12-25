module
public import TriAPX.WallRecovery

/-! Lattice separation by a finite face function. The function can
be a signed sum of potentials of any number of contact cycles. -/
@[expose] public section
namespace TriAPX
open Finset

abbrev FaceField := Site → Ray → ℤ

def jumpAt (V : FaceField) (z : Site) (i : Ray) := V z i - V z (before i)

theorem enclose_field {X U : Finset Site} {V : FaceField} {z : Site} {i : Ray}
    (finite : ∀ t ∉ U, ∀ k, V t k = 0)
    (travel : ∀ t k, V t k = V (move t k) (before (opp k)))
    (flat : ∀ t ∉ X, ∀ k, jumpAt V t k = 0) (nz : V z i ≠ 0) :
    Enclosed X z := by
  classical
  let A := U.filter fun t => ∃ k, V t k ≠ 0
  have mem {t : Site} {k : Ray} (h : V t k ≠ 0) : t ∈ A :=
    mem_filter.mpr ⟨Classical.byContradiction fun n => h (finite t n k),k,h⟩
  refine ⟨A,mem nz,?_⟩
  intro t ht off y adj
  obtain ⟨k,hk⟩ := (mem_filter.mp ht).2
  obtain ⟨q,rfl⟩ := adj.ray
  have e := ray_constant (a := V t) (flat t off) k q
  rw [e,travel] at hk
  exact mem hk

/-- Enclosure of the boundary propagates to the whole filled region. -/
theorem Enclosed.trans {X Y : Finset Site} {z : Site} (hz : Enclosed Y z)
    (rim : ∀ y ∈ Y, Enclosed X y) : Enclosed X z := by
  classical
  obtain ⟨A,hz,s⟩ := hz
  have each (i : Y) : ∃ B, i.val ∈ B ∧ Sealed X B := rim i i.property
  choose B hb sb using each
  refine ⟨A ∪ univ.biUnion B,mem_union_left _ hz,?_⟩
  intro t ht off y adj
  have step (i : Y) (h : t ∈ B i) : y ∈ A ∪ univ.biUnion B :=
    mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,sb i t h off y adj⟩)
  rcases mem_union.mp ht with u|v
  · by_cases h : t ∈ Y
    · exact step ⟨t,h⟩ (hb _)
    exact mem_union_left _ (s t u h y adj)
  obtain ⟨i,_,h⟩ := mem_biUnion.mp v
  exact step i h

end TriAPX
