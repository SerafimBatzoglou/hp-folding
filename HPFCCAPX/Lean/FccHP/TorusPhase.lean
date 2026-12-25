module

public import FccHP.TorusRows

/-! Exact-one constraints at all three internal edges of each
surviving up face admit just the two uniform selections. -/
@[expose] public section
namespace FccHP.Torus

def Intact (U V : Point → Prop) := ∀ p, up p →
  (U p ↔ ¬ V p) ∧ (U p ↔ ¬ V (west p)) ∧ (U p ↔ ¬ V (south p))

def Uniform (U V : Point → Prop) :=
  ((∀ p, up p → U p) ∧ (∀ p, down p → ¬ V p)) ∨
  ((∀ p, up p → ¬ U p) ∧ (∀ p, down p → V p))

variable {U V : Point → Prop}

theorem Intact.constant (h : Intact U V) : ConstantAlong V := by
  intro p a
  obtain ⟨l,m,n⟩ := h p a
  exact ⟨not_iff_not.mp (l.symm.trans m),not_iff_not.mp (l.symm.trans n)⟩

theorem Intact.uniform (h : Intact U V) : Uniform U V := by
  have c := h.constant
  by_cases b : V (0,2)
  · have all := fun p a => (propagation c (p := p) a).mpr b
    exact .inr ⟨fun p a u => (h p a).1.mp u (all p (adj_alive a).1),all⟩
  have none := fun p a v => b ((propagation c (p := p) a).mp v)
  exact .inl ⟨fun p a => (h p a).1.mpr (none p (adj_alive a).1),none⟩

theorem Uniform.intact (h : Uniform U V) : Intact U V := by
  intro p a
  obtain ⟨x,y,z⟩ := adj_alive a
  rcases h with ⟨l,r⟩|⟨l,r⟩
  · simp [l p a,r _ x,r _ y,r _ z]
  · simp [l p a,r _ x,r _ y,r _ z]

theorem exact_phase : Intact U V ↔ Uniform U V := ⟨Intact.uniform,Uniform.intact⟩

end FccHP.Torus
