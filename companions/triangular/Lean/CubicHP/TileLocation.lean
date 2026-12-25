module

public import CubicHP.Collect

/-! The chosen centers leave positive bounded coordinates and give
    the correct checkerboard colors to both kinds of rail. -/
@[expose] public section
namespace CubicHP.Build
variable {g : ℕ} {e : Fin g} {a : Rail}

theorem base_bound (h : a ∈ tile (base e)) : Bound g a := by
  obtain ⟨i,j⟩ := in_square.mp (address_mem e)
  have := tile_box i j h
  have := Nat.sqrt_le_self g
  unfold side at *
  unfold Bound
  omega

theorem base_color (e : Fin g) : Color (base e) true := by
  simp only [Color,base,center,Bool.toNat_true]
  omega

theorem leaf_color (h : a ∈ (leaves (base e)).arms) : Color a false := by
  have col := base_color e
  simp only [Crew.arms,leaves,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;>
    simp only [Color,Bool.toNat_true,Bool.toNat_false] at col ⊢ <;> omega

theorem spare_color (h : a ∈ spares (base e)) : Color a true := by
  have col := base_color e
  simp only [spares,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> simp only [Color,Bool.toNat_true] at col ⊢ <;> omega

theorem base_disjoint {i j : Fin g} (ne : i ≠ j) :
    Disjoint {a | a ∈ tile (base i)} {a | a ∈ tile (base j)} :=
  Set.disjoint_left.mpr fun _ x y => ne (address_inj (tile_unique x y))

theorem spares_disjoint (b : Rail) :
    Disjoint {a | a ∈ (leaves b).rails b} {a | a ∈ spares b} := by
  have d := tile_distinct b
  rw [tile_split,List.nodup_append'] at d
  exact Set.disjoint_left.mpr fun _ h k => d.2.2 h k

end CubicHP.Build
