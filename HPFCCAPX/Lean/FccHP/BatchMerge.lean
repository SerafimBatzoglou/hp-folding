module

public import FccHP.BatchRestrict

/-! Take any packing in each component independently. -/
@[expose] public section
namespace FccHP.Tripartite
open Coding
variable {I : Type} {s t : I → ℕ} {g n D : ℕ}
  {B : ∀ i, Tripartite (Fin (t i)) (s i)}
  {E : (Σ i, Fin (s i)) ≃ Fin g} {V : (Σ i, Fin (t i)) ≃ Fin n}
  {i j : I} {x y z : Fin (s i)}

variable {p : ∀ i, Selection (s i)}

def mergePack (E : (Σ i, Fin (s i)) ≃ Fin g) (p : ∀ i, Selection (s i)) :
    Selection g := fun u =>
  let a := E.symm u
  (p a.1 a.2).map (Prod.map (idx E a.1) (idx E a.1))

theorem merge_at : mergePack E p (idx E i x) = (p i x).map (Prod.map (idx E i) (idx E i)) := by
  unfold mergePack idx
  rw [Equiv.symm_apply_apply]

theorem merge_some {u v : Fin g} (e : mergePack E p (idx E i x) = some (u,v)) :
    ∃ y z, p i x = some (y,z) ∧ u = idx E i y ∧ v = idx E i z := by
  rw [merge_at,Option.map_eq_some_iff] at e
  obtain ⟨⟨y,z⟩,a,r⟩ := e
  exact ⟨y,z,a,(congrArg Prod.fst r).symm,(congrArg Prod.snd r).symm⟩

theorem merge_packing (h : ∀ i, (B i).Packing (p i)) :
    (batch B E V).Packing (mergePack E p) := by
  constructor
  · intro u v w a
    obtain ⟨i,x,rfl⟩ := idx_cases E u
    obtain ⟨y,z,l,rfl,rfl⟩ := merge_some a
    exact batch_forms.mpr ((h i).forms _ _ _ l)
  · intro a b ne l r l' r' e f
    obtain ⟨i,x,rfl⟩ := idx_cases E a
    obtain ⟨j,x',rfl⟩ := idx_cases E b
    obtain ⟨y,z,u,rfl,rfl⟩ := merge_some e
    obtain ⟨y',z',w,rfl,rfl⟩ := merge_some f
    by_cases eq : i = j
    · subst j
      obtain ⟨l,r⟩ := (h i).separate x x' (fun e => ne (congrArg _ e)) _ _ _ _ u w
      exact ⟨fun e => l (idx_inj E i e),fun e => r (idx_inj E i e)⟩
    exact ⟨fun t => eq (same_idx t),fun t => eq (same_idx t)⟩

theorem restrict_merge (E : (Σ i, Fin (s i)) ≃ Fin g) (p : ∀ i, Selection (s i)) (i : I) :
    restrictPack E (mergePack E p) i = p i := by
  funext x
  unfold restrictPack
  rw [merge_at]
  cases e : p i x with
  | none => rfl
  | some a =>
    obtain ⟨y,z⟩ := a
    simp [local_idx]

end FccHP.Tripartite
