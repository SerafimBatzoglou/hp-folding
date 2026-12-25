module

public import CubicHP.SplitData

/-! The number of clauses and occurrence degree increase by at
    most the common factor 1+6D, even with repeated literals. -/
@[expose] public section
namespace CubicHP.Clause.Edges
variable {l m e H D : ℕ} {F : Formula l m} {E : Edges F e}

theorem Expands.size (h : E.Expands D H) : l+e*2 ≤ (1+6*D)*l := by
  have sub : Finset.univ ⊆ Finset.univ.biUnion E.incident := by
    intro j hj
    exact Finset.mem_biUnion.mpr ⟨E.src j,Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hj,.inl rfl⟩⟩
  have le := ((Finset.card_le_card sub).trans Finset.card_biUnion_le).trans
    (Finset.sum_le_sum (g := fun _ => D) (fun i _ => h.degree i))
  rw [Finset.card_univ,Fintype.card_fin,Finset.sum_const,Finset.card_univ,
    Fintype.card_congr (index (l := l)),Fintype.card_fin,smul_eq_mul] at le
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (6*D),← Nat.mul_assoc]
  rw [Nat.mul_assoc,Nat.mul_comm 3,← Nat.mul_assoc] at le
  rw [Nat.mul_assoc,Nat.mul_comm 6,← Nat.mul_assoc]
  omega

def extras (l : ℕ) (j : Fin e) : Finset (Occ (l+e*2)) :=
  Finset.univ.image (fun p : Bit × Fin 3 => (extra l j p.1,p.2))

theorem Expands.bound (h : E.Expands D H) : Bounded E.splitFormula (1+6*D) := by
  intro v
  obtain ⟨i,rfl⟩ := index.surjective v
  let y : Occ (l+e*2) := (original i.1,i.2)
  have sub : fiber E.splitFormula (index i) ⊆
      {y} ∪ (E.incident i).biUnion (extras l) := by
    rintro ⟨c,k⟩ z
    have a := (Finset.mem_filter.mp z).2
    obtain ⟨d,rfl⟩ := block.surjective c
    rcases d with d|⟨j,b⟩
    · change E.splitFormula.var (original d,k) = _ at a
      rw [old_var,Equiv.apply_eq_iff_eq] at a
      subst i
      exact Finset.mem_union.mpr (.inl (Finset.mem_singleton.mpr rfl))
    · change E.splitFormula.var (extra l j b,k) = _ at a
      rw [new_var,Equiv.apply_eq_iff_eq] at a
      refine Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨j,?_,
        Finset.mem_image.mpr ⟨(b,k),Finset.mem_univ _,rfl⟩⟩))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by split at a <;> simp [a]⟩
  have each (j : Fin e) : (extras l j).card ≤ 6 := Finset.card_image_le.trans (by decide)
  refine ((Finset.card_le_card sub).trans (Finset.card_union_le _ _)).trans ?_
  rw [Finset.card_singleton]
  refine Nat.add_le_add_left (Finset.card_biUnion_le.trans ?_) _
  refine (Finset.sum_le_sum (g := fun _ => 6) (fun i _ => each i)).trans ?_
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (h.degree _)

end CubicHP.Clause.Edges
