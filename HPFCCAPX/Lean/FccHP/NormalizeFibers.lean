module

public import FccHP.NormalizeBoundary

/-! Number copies in original order, preserving even empty fibers. -/
@[expose] public section
namespace FccHP.Normalize
open Expander Mix Power
variable {V X I A : Type} {m n N r D : ℕ}

variable [DecidableEq V] (name : Fin n → V)

def copies (v : V) := (List.finRange n).filter (fun i => decide (name i = v))

theorem copies_mem {v : V} {i : Fin n} : i ∈ copies name v ↔ name i = v := by
  simp [copies,List.mem_finRange]

theorem copies_unique (v : V) : (copies name v).Nodup :=
  (List.nodup_finRange _).filter _

abbrev width (v : V) := (copies name v).length

def number (v : V) : Fin (width name v) ≃ {x // name x = v} where
  toFun i := ⟨(copies name v).get i,(copies_mem name).mp (List.get_mem _ _)⟩
  invFun x := ⟨(copies name v).idxOf x.val,
    List.idxOf_lt_length_of_mem ((copies_mem name).mpr x.property)⟩
  left_inv i := Fin.ext ((copies_unique name v).idxOf_getElem i.val i.isLt)
  right_inv x := Subtype.ext (List.idxOf_get (List.idxOf_lt_length_of_mem
    ((copies_mem name).mpr x.property)))

def index (v : V) (i : Fin (width name v)) := (number name v i).val

theorem name_index (v : V) (i : Fin (width name v)) :
    name (index name v i) = v := (number name v i).property

def identify : (Σ v, Fin (width name v)) ≃ Fin n :=
  (Equiv.sigmaCongrRight (number name)).trans (Equiv.sigmaFiberEquiv name)

def ports (D : ℕ) : (Σ v, Fin (width name v) × Fin D) ≃ Fin n × Fin D :=
  (Equiv.sigmaProdDistrib (fun v => Fin (width name v)) (Fin D)).symm.trans
    ((identify name).prodCongr (Equiv.refl _))

def wire (L : ∀ k, Equiv.Perm (Fin k × Fin D)) : Equiv.Perm (Fin n × Fin D) :=
  (ports name D).permCongr (Equiv.sigmaCongrRight (fun v => L (width name v)))

theorem route (L : ∀ k, Equiv.Perm (Fin k × Fin D)) (v : V)
    (e : Fin (width name v) × Fin D) :
    wire name L (ports name D ⟨v,e⟩) = ports name D ⟨v,L _ e⟩ := by
  rw [wire,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rfl

theorem common (L : ∀ k, Equiv.Perm (Fin k × Fin D)) (e : Fin n × Fin D) :
    name (wire name L e).1 = name e.1 := by
  obtain ⟨⟨v,k⟩,rfl⟩ := (ports name D).surjective e
  rw [route]
  exact (name_index _ _ _).trans (name_index _ _ _).symm

end FccHP.Normalize
