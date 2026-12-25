module

public import CubicHP.Profile

/-! Count rails of the actual patch whose four transverse neighbors
    all lie in complete tiles. -/
@[expose] public section
namespace CubicHP.Build

def protectedRails (n : ℕ) (s : Finset Index) := lanes n s \ rim n s

theorem lanes_exact (n : ℕ) (s : Finset Index) : (lanes n s).card = 8*s.card := by
  have dis : (s : Set Index).PairwiseDisjoint (fun p => (tile (center n p)).toFinset) := by
    intro p _ q _ ne
    exact Finset.disjoint_left.mpr fun _ hp hq => ne (tile_unique
      (List.mem_toFinset.mp hp) (List.mem_toFinset.mp hq))
  have eight (p : Index) : (tile (center n p)).toFinset.card = 8 :=
    (List.toFinset_card_of_nodup (tile_distinct _)).trans (by simp [tile,offsets])
  rw [lanes,Finset.card_biUnion dis]
  simp only [eight,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]

theorem rail_neighbors {a : Rail} {s : Finset Index} {n : ℕ} (h : a ∈ protectedRails n s) :
    a ∈ lanes n s ∧ ∀ t ∈ steps, a+t ∈ lanes n s := by
  obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp h
  refine ⟨mem,fun t ht => ?_⟩
  by_contra bad
  exact out (Finset.mem_filter.mpr ⟨mem,t,ht,bad⟩)

theorem lost_rails {g : ℕ} (s : Finset (Fin g)) :
    8*g ≤ (protectedRails (side g) (s.image address)).card + 40*(g-s.card) + 480*g.sqrt := by
  have sub : rim (side g) (s.image address) ⊆ lanes (side g) (s.image address) :=
    Finset.filter_subset ..
  have eq := Finset.card_sdiff_add_card_eq_card sub
  rw [lanes_exact,Finset.card_image_of_injective _ address_inj] at eq
  have := patch_rim s
  unfold protectedRails
  omega

end CubicHP.Build
