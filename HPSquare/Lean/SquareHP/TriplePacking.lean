module

public import SquareHP.TripleList
public import CubicHP.Packing

/-! Equivalence between edge-disjoint triangles and real rows of
    the three-dimensional matching list. -/
@[expose] public section
namespace SquareHP.Rails.TripleList
variable {g : ℕ} {G : CubicHP.Graph g} {L : List (Triple g)} (pos : 0 < g)
  (spec : ∀ t, t ∈ L ↔ G.triangle t)
include pos spec

theorem to_packing {M : Finset ℕ} (m : (input L pos).Feasible M) :
    G.Packing (unpack L pos M) := by
  refine ⟨fun t h => (spec t).mp (member L pos h),?_,?_,?_⟩
  all_goals
    intro t ht u hu e
    obtain ⟨i,a,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨j,b,rfl⟩ := Finset.mem_image.mp hu
    apply congrArg
    apply agree L pos m (Finset.mem_filter.mp a).1 (Finset.mem_filter.mp b).1
  · exact .inl e
  · exact .inr (.inl e)
  exact .inr (.inr e)

theorem of_packing {P : Finset (Triple g)} (p : G.Packing P) :
    ∃ M, (input L pos).Feasible M ∧ M.card = P.card := by
  have r (t) (h : t ∈ P) := row_exists L pos ((spec t).mpr (p.valid t h))
  choose! idx v w using r
  have inj : Set.InjOn idx ↑P := by
    intro x hx y hy e
    exact (w x hx).symm.trans ((congrArg (entry L pos) e).trans (w y hy))
  refine ⟨P.image idx,⟨?_,?_⟩,Finset.card_image_of_injOn inj⟩
  · intro i h
    obtain ⟨t,a,rfl⟩ := Finset.mem_image.mp h
    exact (v t a).trans_le (le_max_right _ _)
  intro i hi j hj d
  obtain ⟨t,a,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨u,b,rfl⟩ := Finset.mem_image.mp hj
  have ne : t ≠ u := fun e => d (congrArg idx e)
  change (entry L pos (idx t)).1.val ≠ (entry L pos (idx u)).1.val ∧
    (entry L pos (idx t)).2.1.val ≠ (entry L pos (idx u)).2.1.val ∧
    (entry L pos (idx t)).2.2.val ≠ (entry L pos (idx u)).2.2.val
  rw [w _ a,w _ b]
  exact ⟨fun e => ne (p.ac a b (Fin.ext e)),fun e => ne (p.ab a b (Fin.ext e)),
    fun e => ne (p.bc a b (Fin.ext e))⟩

end SquareHP.Rails.TripleList
