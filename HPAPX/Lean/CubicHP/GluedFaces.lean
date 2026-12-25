module

public import CubicHP.GluedGraph

/-! A triangle in the glued graph projects to a local triangle.
    A private corner fixes two incident edges in one gadget, and
    simplicity then fixes the third edge there as well. -/
@[expose] public section
namespace CubicHP.Patch
variable {p n : ℕ} (S : System p n)

def face (t : Fin p) (i j k : Fin 33) : EdgeTriple (count p n 27) :=
  (edge S t i,edge S t j,edge S t k)

variable {S} (C : Covered S)
theorem global_triangle {i j k : Fin 33} (t : Fin p) (h : triangle i j k) :
    (graph C).triangle (face S t i j k) := by
  simp only [Graph.triangle,graph,face,pair_edge C legal_ac,pair_edge C legal_ab,
    pair_edge C legal_bc,ends]
  exact ⟨congrArg _ h.1,congrArg _ h.2.1,congrArg _ h.2.2⟩

theorem localize {a : EdgeTriple (count p n 27)} (h : (graph C).triangle a) :
    ∃ t i j k, triangle i j k ∧ face S t i j k = a := by
  obtain ⟨x,y,z⟩ := a
  obtain ⟨t,i,rfl⟩ := edge_cover C x
  obtain ⟨u,j,rfl⟩ := edge_cover C y
  obtain ⟨v,k,rfl⟩ := edge_cover C z
  simp only [Graph.triangle,graph,pair_edge C legal_ac,pair_edge C legal_ab,
    pair_edge C legal_bc,ends] at h
  obtain ⟨a,at'⟩ := corner_key S h.1
  obtain ⟨b,bt⟩ := corner_key S h.2.1
  obtain ⟨c,ct⟩ := corner_key S h.2.2
  have tri : triangle i j k := ⟨a,b,c⟩
  have two : u = t ∨ u = v ∨ v = t := by
    rcases no_shared_face i j k tri with r|r|r
    · rcases (internal _ r).1 with d|d
      · exact .inl (at' (a.symm ▸ d))
      · exact .inr (.inr (ct (c.symm ▸ d)))
    · exact (internal _ r).2.1.elim (fun d => .inl (at' d)) (fun d => .inr (.inl (bt d)))
    · exact (internal _ r).2.2.elim (fun d => .inr (.inl (bt (b.symm ▸ d))))
        (fun d => .inr (.inr (ct d)))
  rcases two with e|e|e
  · subst u
    refine ⟨t,i,j,k,tri,Prod.ext rfl (Prod.ext rfl ?_)⟩
    apply (ends_iff S legal_bc).mp
    simp only [ends,Prod.mk.injEq]
    exact ⟨by rw [← h.2.1,b],by rw [h.2.2,c]⟩
  · subst v
    refine ⟨u,i,j,k,tri,Prod.ext ?_ rfl⟩
    apply (ends_iff S legal_ac).mp
    simp only [ends,Prod.mk.injEq]
    exact ⟨by rw [← h.1,a],by rw [← h.2.2,c]⟩
  · subst v
    refine ⟨t,i,j,k,tri,Prod.ext rfl (Prod.ext ?_ rfl)⟩
    apply (ends_iff S legal_ab).mp
    simp only [ends,Prod.mk.injEq]
    exact ⟨by rw [h.1,a],by rw [h.2.1,b]⟩

theorem face_unique {i j k i' j' k' : Fin 33} {t u : Fin p}
    (h : triangle i j k) (e : face S t i j k = face S u i' j' k') :
    t = u ∧ i = i' ∧ j = j' ∧ k = k' := by
  simp only [face,Prod.mk.injEq] at e
  have a := edge_key S e.1
  have b := edge_key S e.2.1
  have c := edge_key S e.2.2
  exact ⟨(no_shared_face _ _ _ h).elim a.2 (fun h => h.elim b.2 c.2),a.1,b.1,c.1⟩

end CubicHP.Patch
