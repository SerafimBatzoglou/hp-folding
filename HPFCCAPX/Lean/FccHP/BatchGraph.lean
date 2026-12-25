module

public import FccHP.ThresholdWord
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Disjoint union with separate numberings for vertices and edges.
Every local edge uses a local vertex, so a triangle cannot switch blocks. -/
@[expose] public section
namespace FccHP.Tripartite
open Coding
variable {I : Type} {s t : I → ℕ} {g n D : ℕ}
  {B : ∀ i, Tripartite (Fin (t i)) (s i)}
  {E : (Σ i, Fin (s i)) ≃ Fin g} {V : (Σ i, Fin (t i)) ≃ Fin n}
  {i j : I} {x y z : Fin (s i)}

def idx (E : (Σ i, Fin (s i)) ≃ Fin g) (i : I) (x : Fin (s i)) : Fin g := E ⟨i,x⟩

theorem idx_inj (E : (Σ i, Fin (s i)) ≃ Fin g) (i : I) :
    Function.Injective (idx E i) := by
  intro x y h
  simpa using E.injective h

theorem same_idx {u : Fin (s j)} (h : idx E i x = idx E j u) : i = j :=
  congrArg Sigma.fst (E.injective h)

theorem idx_cases (E : (Σ i, Fin (s i)) ≃ Fin g) (x : Fin g) : ∃ i a, x = idx E i a := by
  obtain ⟨⟨i,a⟩,e⟩ := E.surjective x
  exact ⟨i,a,e.symm⟩

def batchRow (E : (Σ i, Fin (s i)) ≃ Fin g) (V : (Σ i, Fin (t i)) ≃ Fin n)
    (A : ∀ i, Fin (s i) → Fin (t i) × Fin (t i)) (x : Fin g) :=
  let a := E.symm x
  Prod.map (idx V a.1) (idx V a.1) (A a.1 a.2)

def batch (B : ∀ i, Tripartite (Fin (t i)) (s i))
    (E : (Σ i, Fin (s i)) ≃ Fin g) (V : (Σ i, Fin (t i)) ≃ Fin n) : Tripartite (Fin n) g :=
  ⟨batchRow E V (fun i => (B i).ab),batchRow E V (fun i => (B i).bc),
    batchRow E V (fun i => (B i).ac)⟩

theorem batch_row (A : ∀ i, Fin (s i) → Fin (t i) × Fin (t i)) :
    batchRow E V A (idx E i x) = Prod.map (idx V i) (idx V i) (A i x) := by
  unfold batchRow idx
  rw [Equiv.symm_apply_apply]

theorem batch_forms :
    (batch B E V).Forms (idx E i x) (idx E i y) (idx E i z) ↔ (B i).Forms x y z := by
  simp only [Forms,batch,batch_row,Prod.map,(idx_inj V i).eq_iff]

theorem same_block {u v : Fin g} (h : (batch B E V).Forms (idx E i x) u v) :
    ∃ y z, u = idx E i y ∧ v = idx E i z ∧ (B i).Forms x y z := by
  obtain ⟨j,y,rfl⟩ := idx_cases E u
  obtain ⟨l,z,rfl⟩ := idx_cases E v
  have a := h.1
  have b := h.2.2
  simp only [batch,batch_row,Prod.map] at a b
  have e : i = j := same_idx a
  have f : i = l := same_idx b
  subst j l
  exact ⟨y,z,rfl,rfl,batch_forms.mp h⟩

end FccHP.Tripartite
