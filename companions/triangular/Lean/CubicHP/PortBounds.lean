module

public import CubicHP.PortEdges

/-! Every incident edge belongs to the local block and distinct
    outgoing ports crossing the local cut give distinct global cut edges. -/
@[expose] public section
namespace CubicHP.Expansion
open Clause
variable {d D H : ℕ} (G : Steps d) {l m : ℕ} (F : Formula l m)

theorem on_block (v : Fin m) (j : Fin ((l*3)*d))
    (h : F.var ((globalEdges G F).src j) = v) : ∃ p, embed F v p = j := by
  obtain ⟨i,eq⟩ := covered F _ h
  change point F v i = (serial.symm j).1 at eq
  exact ⟨(i,(serial.symm j).2),by simp [embed,eq]⟩

theorem incident_le (v : Fin m) (i : Fin (fiber F v).card) :
    ((globalEdges G F).incident (point F v i)).card ≤ (around G i).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := embed F v) (s := around G i))
  intro j hj
  have a := (Finset.mem_filter.mp hj).2
  have h : F.var ((globalEdges G F).src j) = v := by
    rcases a with e|e
    · rw [e,owner]
    · rw [(globalEdges G F).same j,e,owner]
  obtain ⟨p,rfl⟩ := on_block G F v j h
  rw [(endpoints G F v p).1,(endpoints G F v p).2] at a
  exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    a.imp (fun e => distinct F v e) (fun e => distinct F v e)⟩,rfl⟩

def indices (v : Fin m) (U : Finset (Occ l)) :=
  Finset.univ.filter (fun i => point F v i ∈ U)

theorem indices_card (v : Fin m) {U : Finset (Occ l)} (sub : U ⊆ fiber F v) :
    (indices F v U).card = U.card := by
  rw [← Finset.card_image_of_injective _ (distinct F v)]
  congr 1
  ext x
  constructor
  · intro h
    obtain ⟨i,m,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp m).2
  · intro h
    obtain ⟨i,rfl⟩ := covered F x (Finset.mem_filter.mp (sub h)).2
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

theorem crossing_le (v : Fin m) (U : Finset (Occ l)) :
    (crossing G (indices F v U)).card ≤ ((globalEdges G F).cut U).card := by
  apply Finset.card_le_card_of_injOn (embed F v) _ (embed_inj F v).injOn
  intro p hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ?_⟩
  rw [(endpoints G F v p).1,(endpoints G F v p).2]
  simpa [crossing,indices] using hp

theorem local_bounds (h : Family G D H) : (globalEdges G F).Local D H := by
  constructor
  · intro x
    obtain ⟨i,e⟩ := covered F x rfl
    rw [← e]
    exact (incident_le G F _ i).trans (h.incidence _ _)
  · intro v U sub small
    have eq := indices_card F v sub
    have lo := h.expand _ (indices F v U) (by rwa [eq])
    exact eq.ge.trans (lo.trans (Nat.mul_le_mul_left _ (crossing_le G F v U)))

end CubicHP.Expansion
