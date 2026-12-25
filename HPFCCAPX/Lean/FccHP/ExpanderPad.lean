module

public import FccHP.ExpanderCut

/-! Fold m vertices onto n by their residues, with c copies of each
port. Fill the remaining slots with loops. All numberings are explicit. -/
@[expose] public section
namespace FccHP.Expander
variable {n m c D : ℕ}

def labels (hi : m ≤ c*n) : Fin m ⊕ Fin (c*n-m) ≃ Fin c × Fin n :=
  (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hi))).trans finProdFinEquiv.symm

def residue (hi : m ≤ c*n) (i : Fin m) := (labels hi (.inl i)).2

theorem residue_cast (lo : n ≤ m) (hi : m ≤ c*n) (k : Fin n) :
    residue hi (Fin.castLE lo k) = k := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt k.isLt

def relabel (hi : m ≤ c*n) (D : ℕ) :
    (Fin m × Fin D) ⊕ (Fin (c*n-m) × Fin D) ≃ Fin n × Fin (c*D) :=
  let v := (labels hi).trans (Equiv.prodComm _ _)
  let a := (Equiv.sumProdDistrib _ _ (Fin D)).symm.trans (v.prodCongr (Equiv.refl _))
  (a.trans (Equiv.prodAssoc _ _ _)).trans ((Equiv.refl _).prodCongr finProdFinEquiv)

def pad (hi : m ≤ c*n) (P : Equiv.Perm (Fin m × Fin D)) : Equiv.Perm (Fin n × Fin (c*D)) :=
  (relabel hi D).permCongr (P.sumCongr (Equiv.refl _))

def embed (hi : m ≤ c*n) (e : Fin m × Fin D) := relabel hi D (.inl e)

theorem embed_inj (hi : m ≤ c*n) : Function.Injective (embed (D := D) hi) :=
  fun _ _ h => Sum.inl.inj ((relabel hi _).injective h)

theorem pad_embed (hi : m ≤ c*n) (P : Equiv.Perm (Fin m × Fin D)) (e : Fin m × Fin D) :
    pad hi P (embed hi e) = embed hi (P e) := by
  rw [pad,embed,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rfl

theorem pad_cuts (lo : n ≤ m) (hi : m ≤ c*n) {P : Equiv.Perm (Fin m × Fin D)}
    (h : Cuts P) : Cuts (pad hi P) := by
  intro u
  let w := fun i => u (residue hi i)
  have a (b : Bool) : (color u b).card ≤ (color w b).card := by
    refine Finset.card_le_card_of_injOn (Fin.castLE lo) ?_ (Fin.castLE_injective lo).injOn
    intro k g
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [show w (Fin.castLE lo k) = u k by simp [w,residue_cast]]
      exact (Finset.mem_filter.mp g).2⟩
  apply ((min_le_min (a false) (a true)).trans (h w)).trans
  refine Finset.card_le_card_of_injOn (embed hi) ?_ (embed_inj hi).injOn
  intro e he
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rw [pad_embed]
  exact (Finset.mem_filter.mp he).2

end FccHP.Expander
