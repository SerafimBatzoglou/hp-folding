module

public import FccHP.TorusMatching

/-! Test one fixed rim edge per element of part zero. Each absent
element costs either one broken gadget or this uncovered edge.
The internal and rim charges are disjoint. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}
variable {n m : ℕ} {M : Scheme n m} {i j : Fin m}
  {a b c : Node n m} {e : Arc n m}
variable {F H : Face n m}
variable {k l r : Index n m}
variable {k' l' r' : Index n m} {c₀ : Selection (count n m)}
  {L : Finset (Fin m)} {A : Finset (Face n m)}

def missed (M : Scheme n m) (A : Finset (Face n m)) :=
  Finset.univ.filter (fun v : Fin n => outside m 0 v false 0 ∈ holes M A)

theorem missed_bound (M : Scheme n m) (A : Finset (Face n m)) :
    (missed M A).card ≤ ((holes M A).filter onRim).card := by
  refine Finset.card_le_card_of_injOn (fun v => outside m 0 v false 0) ?_ ?_
  · intro v h
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).2,?_⟩
    have a := (slot_facts 0 0 false).1
    exact (shared_iff a.1 _).mpr a
  · exact fun _ _ _ _ e => (outside_inj e).2.1

theorem rim_account (P : Packed M A) (full : Full M) (v : Fin n) (ok : v ∉ missed M A) :
    ∃ j ∈ extract M A ∪ broken M A, M j 0 = v := by
  obtain ⟨i,rfl⟩ := full 0 v
  let w := slot 0 0 false
  have r : rim w.1 w.2 := (slot_facts 0 0 false).1
  have e : part (dart w.1 w.2).1 = 0 := (slot_facts 0 0 false).2.1
  have a : arc M i w.1 w.2 ∈ pool M := (pool_iff full).mpr ⟨i,w.1,w.2,r.1,rfl⟩
  have b : outside m 0 (M i 0) false 0 ∉ holes M A :=
    fun m => ok (Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩)
  rw [outside_eq] at b
  obtain ⟨F,u,t⟩ := (covered a).mp b
  obtain ⟨j,l,rfl⟩ := (boundary_faces r).mp ⟨P.legal _ u,t⟩
  rw [e] at l
  refine ⟨j,Finset.mem_union.mpr ?_,l.symm⟩
  by_cases h : j ∈ broken M A
  · exact .inr h
  exact .inl ((extract_spec P full h r.1).mpr u)

theorem extract_bound (P : Packed M A) (full : Full M) :
    n ≤ (extract M A).card + (holes M A).card := by
  let X := extract M A ∪ broken M A
  have sub : Finset.univ ⊆ X.image (fun j => M j 0) ∪ missed M A := by
    intro v _
    by_cases h : v ∈ missed M A
    · exact Finset.mem_union_right _ h
    exact Finset.mem_union_left _ (Finset.mem_image.mpr (rim_account P full v h))
  have t := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ,Fintype.card_fin] at t
  have a := Finset.card_image_le (s := X) (f := fun j => M j 0)
  have b : X.card ≤ (extract M A).card + (broken M A).card := Finset.card_union_le _ _
  have := missed_bound M A
  have := broken_count M A
  have := Finset.card_filter_add_card_filter_not (s := holes M A) onRim
  omega

theorem recovery (full : Full M) (ok : (graph M).Packing c₀) :
    Matching M (recover M c₀) ∧ n - (recover M c₀).card ≤ 3*(count n m-c₀.size) := by
  have P := packed full ok
  refine ⟨extract_matching P full,?_⟩
  have l := extract_bound P full
  rw [hole_count full ok] at l
  unfold recover
  omega

end FccHP.Torus
