module

public import CubicHP.BoxNetwork

/-! Tile the cubic lattice by disjoint odd-side cubes. Among the possible
common offsets there is one that puts every anchor strictly inside.
Each anchor forbids at most two offsets for each of its three axes. -/
@[expose] public section
namespace CubicHP.Ratio.Grid

def radius (m : ℕ) : ℤ := 3*(m:ℤ)+1

def side (m : ℕ) : ℤ := 2*radius m+1
theorem side_pos (m : ℕ) : 0 < side m := by unfold side radius; omega

def tile (m : ℕ) (s : ℤ) (x : Cell) : Cell :=
  fun a => s + ((x a + radius m - s) / side m) * side m

variable {m : ℕ} {s : ℤ} {x y : Cell}

theorem tile_inside (m : ℕ) (s : ℤ) (x : Cell) : Inside (radius m) (x - tile m s x) := by
  intro a
  have h := side_pos m
  have p := Int.emod_nonneg (x a + radius m - s) h.ne'
  have q := Int.emod_lt_of_pos (x a + radius m - s) h
  have e := Int.emod_add_mul_ediv (x a + radius m - s) (side m)
  rw [mul_comm] at e
  rw [Pi.sub_apply,tile]
  have : side m = 2*radius m+1 := rfl
  omega

theorem same_tile (h : Inside (radius m) (y - tile m s x)) : tile m s y = tile m s x := by
  funext a
  let q := fun p : Cell => (p a + radius m - s) / side m
  let r := fun p : Cell => y a - (s + q p * side m) + radius m
  have bounds (p : Cell) (e : Inside (radius m) (y - tile m s p)) : 0 ≤ r p ∧ r p < side m := by
    have t := e a
    change -radius m ≤ y a - (s + q p * side m) ∧ y a - (s + q p * side m) ≤ radius m at t
    unfold r
    have : side m = 2*radius m+1 := rfl
    omega
  have eq : pack (side m) (q y) (r y) = pack (side m) (q x) (r x) := by
    unfold pack r
    omega
  have p := (pack_eq (bounds y (tile_inside m s y)) (bounds x h) eq).1
  change s + q y * side m = s + q x * side m
  rw [p]

theorem tile_mod (m : ℕ) {s : ℤ} (hs : 0 ≤ s ∧ s < side m) (x : Cell) (a : Axis) :
    tile m s x a % side m = s := by
  rw [tile,Int.add_mul_emod_self_right,Int.emod_eq_of_lt hs.1 hs.2]

def avoid (m : ℕ) (v : Track) (i : ℕ × Axis × Bool) : ℤ :=
  (v i.1 i.2.1 + if i.2.2 then radius m else -radius m) % side m

theorem offset {A : Finset ℕ} (v : Track) (h : A.card ≤ m) :
    ∃ s : ℤ, ∀ i ∈ A, Inside (radius m - 1) (v i - tile m s (v i)) := by
  let bad := (A ×ˢ (Finset.univ : Finset (Axis × Bool))).image (avoid m v)
  have b : bad.card ≤ m*6 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product,show (Finset.univ : Finset (Axis × Bool)).card = 6 by decide]
    exact Nat.mul_le_mul_right _ h
  obtain ⟨s,ls,ns⟩ : ∃ s ∈ Finset.Ico 0 (side m), s ∉ bad := by
    by_contra! e
    have q := Finset.card_le_card (show Finset.Ico 0 (side m) ⊆ bad from fun _ hi => e _ hi)
    rw [Int.card_Ico] at q
    unfold side radius at q
    omega
  have hs := Finset.mem_Ico.mp ls
  refine ⟨s,fun i hi a => ?_⟩
  have d := tile_inside m s (v i) a
  rw [Pi.sub_apply] at d ⊢
  have k (t : Bool) : tile m s (v i) a ≠ v i a + (if t then radius m else -radius m) := by
    intro eq
    apply ns
    refine Finset.mem_image.mpr ⟨(i,a,t), Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,?_⟩
    change (v i a + (if t then radius m else -radius m)) % side m = s
    rw [← eq,tile_mod m hs]
  have p := k true
  have q := k false
  simp only [ite_true,ite_false,Bool.false_eq_true] at p q
  omega

end CubicHP.Ratio.Grid
