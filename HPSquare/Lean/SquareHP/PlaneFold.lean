module

public import SquareHP.Plane

/-! Move in both directions between physical square walks and
    flat walks. All H contacts are preserved. -/
@[expose] public section
namespace SquareHP.Binary
variable {w : Word}

def raise (f : Fold w) : CubicHP.Fold (liftWord w) where
  pos i := embed (f.pos ((ix w).symm i))
  unique _ _ e := (ix w).symm.injective (f.unique (congrArg project e))
  step _ _ h := (embed_adj _ _).mpr (f.step _ _ h)

theorem flat_raise (f : Fold w) : Flat (raise f) := fun _ => rfl

def lower (g : CubicHP.Fold (liftWord w)) (e : Flat g) : Fold w where
  pos i := project (g.pos (ix w i))
  unique := by
    intro i j h
    apply (ix w).injective
    apply g.unique
    exact (embed_project (e _)).symm.trans ((congrArg embed h).trans (embed_project (e _)))
  step _ _ h := by
    rw [← embed_adj,embed_project (e _),embed_project (e _)]
    exact g.step _ _ h

theorem lift_score (f : Fold w) (g : CubicHP.Fold (liftWord w))
    (pos : ∀ i, g.pos (ix w i) = embed (f.pos i)) : g.score = f.score := by
  rw [CubicHP.Fold.score,Fold.score,lift_hs,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.filter_map,Finset.card_map]
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_filter,Equiv.coe_toEmbedding,Function.comp_apply,pos,embed_adj]
  rfl

theorem raise_score (f : Fold w) : (raise f).score = f.score := by
  apply lift_score
  intro i
  simp only [raise,Equiv.symm_apply_apply]

theorem lower_score (g : CubicHP.Fold (liftWord w)) (e : Flat g) :
    (lower g e).score = g.score :=
  (lift_score _ g (fun i => (embed_project (e (ix w i))).symm)).symm

end SquareHP.Binary
