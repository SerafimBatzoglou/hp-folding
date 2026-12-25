module

public import FccHP.BatchGraph

/-! The copy restriction is a literal search in the local edge
numbering. It preserves every selected center in that copy. -/
@[expose] public section
namespace FccHP.Tripartite
open Coding
variable {I : Type} {s t : I → ℕ} {g n D : ℕ}
  {B : ∀ i, Tripartite (Fin (t i)) (s i)}
  {E : (Σ i, Fin (s i)) ≃ Fin g} {V : (Σ i, Fin (t i)) ≃ Fin n}
  {i j : I} {x y z : Fin (s i)}

def localID (E : (Σ i, Fin (s i)) ≃ Fin g) (i : I) (u : Fin g) :=
  (List.finRange (s i)).find? (fun x => idx E i x == u)

theorem local_idx : localID E i (idx E i x) = some x := by
  have f : localID E i (idx E i x) ≠ none := by
    simp [localID,List.find?_eq_none]
  obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp f
  have e := List.find?_some hz
  have hx : z = x := idx_inj E i (beq_iff_eq.mp e)
  exact hx ▸ hz

def restrictPack (E : (Σ i, Fin (s i)) ≃ Fin g) (c : Selection g) (i : I) :
    Selection (s i) := fun x => do
  let (u,v) ← c (idx E i x)
  let y ← localID E i u
  let z ← localID E i v
  return (y,z)

variable {c : Selection g}

theorem restrict_eq (h : (batch B E V).Packing c) :
    restrictPack E c i x = some (y,z) ↔ c (idx E i x) = some (idx E i y,idx E i z) := by
  constructor
  · intro m
    cases a : c (idx E i x) with
    | none => simp [restrictPack,a] at m
    | some pair =>
      obtain ⟨u,v⟩ := pair
      obtain ⟨y',z',rfl,rfl,_⟩ := same_block (h.forms _ _ _ a)
      simp [restrictPack,a,local_idx] at m
      rw [m.1,m.2]
  · intro a
    simp [restrictPack,a,local_idx]

theorem restrict_packing (h : (batch B E V).Packing c) (i : I) :
    (B i).Packing (restrictPack E c i) := by
  constructor
  · intro x y z e
    exact batch_forms.mp (h.forms _ _ _ ((restrict_eq h).mp e))
  · intro x x' ne y z y' z' a b
    obtain ⟨l,r⟩ := h.separate _ _ (fun e => ne (idx_inj E i e)) _ _ _ _
      ((restrict_eq h).mp a) ((restrict_eq h).mp b)
    exact ⟨fun e => l (congrArg _ e),fun e => r (congrArg _ e)⟩

theorem restrict_some (h : (batch B E V).Packing c) (i : I) (x : Fin (s i)) :
    (restrictPack E c i x).isSome = (c (idx E i x)).isSome := by
  cases a : c (idx E i x) with
  | none => simp [restrictPack,a]
  | some pair =>
    obtain ⟨u,v⟩ := pair
    obtain ⟨y,z,rfl,rfl,_⟩ := same_block (h.forms _ _ _ a)
    rw [(restrict_eq h).mpr a]
    rfl

end FccHP.Tripartite
