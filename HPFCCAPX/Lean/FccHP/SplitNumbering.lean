module

public import FccHP.SplitCut

/-! Number the occurrences of a variable in input order. Transport a
permutation for each list length to one permutation on all ports. -/
@[expose] public section
namespace FccHP.Clause.Split
variable {v l D : ℕ} {F : Formula v l} {x y : Occ l}
  {W : Wiring l D} {a : Fin v → Bool} {u : Occ l → Bool}

abbrev Width (F : Formula v l) (z : Fin v) := (rows F z).length
abbrev Router (n D : ℕ) := Equiv.Perm (Fin n × Fin D)
abbrev Library (D : ℕ) := ∀ n : ℕ, Router n D

def number (F : Formula v l) (z : Fin v) : Fin (Width F z) ≃ {x // F.name x = z} where
  toFun i := ⟨(rows F z).get i,rows_mem.mp (List.get_mem _ _)⟩
  invFun x := ⟨(rows F z).idxOf x.val,List.idxOf_lt_length_of_mem (rows_mem.mpr x.property)⟩
  left_inv i := Fin.ext ((rows_nodup F z).idxOf_getElem i.val i.isLt)
  right_inv x := Subtype.ext (List.idxOf_get (List.idxOf_lt_length_of_mem (rows_mem.mpr x.property)))

def label (F : Formula v l) (z : Fin v) (i : Fin (Width F z)) := (number F z i).val

@[simp] theorem label_name (F : Formula v l) (z : Fin v) (i : Fin (Width F z)) :
    F.name (label F z i) = z := (number F z i).property

theorem label_inj (F : Formula v l) (z : Fin v) : Function.Injective (label F z) :=
  fun _ _ h => (number F z).injective (Subtype.ext h)

theorem label_exists {z : Fin v} (h : F.name x = z) : ∃ i, label F z i = x := by
  obtain ⟨i,e⟩ := (number F z).surjective ⟨x,h⟩
  exact ⟨i,congrArg Subtype.val e⟩

def ports (F : Formula v l) (D : ℕ) :
    (Σ z, Fin (Width F z) × Fin D) ≃ Port l D :=
  (Equiv.sigmaProdDistrib (fun z => Fin (Width F z)) (Fin D)).symm.trans
    (((Equiv.sigmaCongrRight (number F)).trans
      (Equiv.sigmaFiberEquiv F.name)).prodCongr (Equiv.refl _))

def wire (P : Library D) (F : Formula v l) : Wiring l D :=
  (ports F D).permCongr (Equiv.sigmaCongrRight (fun z => P (Width F z)))

def tag (F : Formula v l) (z : Fin v) (e : Fin (Width F z) × Fin D) : Port l D :=
  (label F z e.1,e.2)

theorem tag_inj (F : Formula v l) (z : Fin v) : Function.Injective (tag (D := D) F z) :=
  fun _ _ h => Prod.ext (label_inj F z (congrArg Prod.fst h)) (congrArg (@Prod.snd (Occ l) (Fin D)) h)

theorem wire_tag (P : Library D) (F : Formula v l) (z : Fin v) (e : Fin (Width F z) × Fin D) :
    wire P F (tag F z e) = tag F z (P (Width F z) e) := by
  change wire P F (ports F D ⟨z,e⟩) = _
  rw [wire,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rfl

theorem wire_local (P : Library D) (F : Formula v l) : Local F (wire P F) := by
  intro e
  obtain ⟨⟨z,j⟩,rfl⟩ := (ports F D).surjective e
  change F.name (wire P F (tag F z j)).1 = F.name (tag F z j).1
  rw [wire_tag]
  simp [tag]

end FccHP.Clause.Split
