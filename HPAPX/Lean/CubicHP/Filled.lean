module

public import CubicHP.Protected

/-! The only spatial input needed for the forward score bound is H
    occupancy in every nominal H plane of each filled rail. -/
@[expose] public section
namespace CubicHP.Build
variable {w : Word} {f : Fold w} {n : ℕ} {s : Finset Index} {x y : ℤ}
  {a : Rail} {l : List ℕ}

def Filled (f : Fold w) (n : ℕ) (s : Finset Index) (x : ℤ) (l : List ℕ) :=
  ∀ y ∈ planes x (core l), ∀ a ∈ lanes n s, f.Occupied (y,a)

def four (y : ℤ) (a : Rail) := steps.image fun t => ((y,a+t) : Site)

theorem four_card (y : ℤ) (a : Rail) : (four y a).card = 4 := by
  have inj : Function.Injective (fun t => ((y,a+t) : Site)) :=
    fun _ _ e => add_left_cancel (Prod.mk.inj e).2
  rw [four,Finset.card_image_of_injective _ inj]
  decide

theorem off_plane {z : ℤ} (ne : z ≠ y) : (z,a) ∉ four y a := by
  intro h
  obtain ⟨_,_,e⟩ := Finset.mem_image.mp h
  exact ne (Prod.mk.inj e).1.symm

theorem Filled.four_neighbors (h : Filled f n s x l)
    (hy : y ∈ planes x (core l)) (ha : a ∈ protectedRails n s) :
    four y a ⊆ nearH f (y,a) := by
  intro z hz
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
  have side : alongX a (a+t) := at_step.mpr (by rwa [add_sub_cancel_left])
  exact Finset.mem_inter.mpr ⟨mem_star.mpr (lateral side y),
    (mem_hydros f).mpr (h _ hy _ ((rail_neighbors ha).2 t ht))⟩

theorem Filled.axial (h : Filled f n s x l) (ha : a ∈ protectedRails n s)
    {z : ℤ} (hz : z ∈ planes x (core l)) (step : z = y-1 ∨ z = y+1) :
    (z,a) ∈ nearH f (y,a) := by
  refine Finset.mem_inter.mpr ⟨mem_star.mpr ?_,
    (mem_hydros f).mpr (h z hz a (rail_neighbors ha).1)⟩
  rcases step with rfl|rfl
  · simpa only [sub_add_cancel] using adj_symm (ahead (y-1) a)
  · exact ahead y a

theorem Filled.five (h : Filled f n s x l)
    (hy : y ∈ planes x (core l)) (ha : a ∈ protectedRails n s) :
    5 ≤ (nearH f (y,a)).card := by
  obtain ⟨z,hz,step⟩ : ∃ z ∈ planes x (core l), z = y-1 ∨ z = y+1 := by
    rcases core_paired l x y hy with e|e
    · exact ⟨_,e,.inl rfl⟩
    · exact ⟨_,e,.inr rfl⟩
  have le := Finset.card_le_card (Finset.insert_subset (h.axial ha hz step)
    (h.four_neighbors hy ha))
  rwa [Finset.card_insert_of_notMem (off_plane (by omega)),four_card] at le

theorem Filled.six (h : Filled f n s x l)
    (hy : y ∈ thick x (core l)) (ha : a ∈ protectedRails n s) :
    6 ≤ (nearH f (y,a)).card := by
  obtain ⟨m,lo,hi⟩ := Finset.mem_filter.mp hy
  have le := Finset.card_le_card (Finset.insert_subset (h.axial ha hi (y := y) (.inr rfl))
    (Finset.insert_subset (h.axial ha lo (y := y) (.inl rfl)) (h.four_neighbors m ha)))
  have ne : (y+1,a) ∉ insert (y-1,a) (four y a) := by
    rw [Finset.mem_insert]
    exact fun hit => hit.elim (fun e => (show y+1 ≠ y-1 by omega) (Prod.mk.inj e).1)
      (off_plane (by omega))
  rwa [Finset.card_insert_of_notMem ne,Finset.card_insert_of_notMem (off_plane (by omega)),
    four_card] at le

end CubicHP.Build
