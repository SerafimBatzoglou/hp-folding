module

public import CubicHP.Tiling

/-! Translate occupied tiles to diagonal positions. Within a tile every
displacement is preserved. A neighbor of any anchor is in the same tile. -/
@[expose] public section
namespace CubicHP.Ratio.Grid

def span (m : ℕ) : ℤ := (m:ℤ) * (2*side m) + radius m + 3

/-- Double the spacing between box slots, then move the center of a slot
by at most one on each axis. The total translation from its old tile
has even coordinate sum, as required for arbitrary long gaps. -/
theorem diagonal {m : ℕ} {I : Type} [Fintype I] (old : I → Cell) (h : Fintype.card I ≤ m) :
    ∃ bank : Bank I (radius m) (span m),
      ∀ i, paint (bank.center i) % 2 = paint (old i) % 2 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin m) by simpa)
  let base := fun i => ((e i).val : ℤ) * (2*side m)
  let pos := fun i => base i + paint (old i) % 2
  have half : side m = 2*radius m+1 := rfl
  have posSide := side_pos m
  refine ⟨⟨fun i _ => pos i,?_,?_⟩,?_⟩
  · intro i x a d
    have p := a d
    change -radius m ≤ x d - pos i ∧ x d - pos i ≤ radius m at p
    have t : 0 ≤ base i := Int.mul_nonneg (by omega) (by omega)
    have u : base i ≤ (m:ℤ)*(2*side m) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    unfold span
    unfold pos at p
    omega
  · intro i j d t p q
    change -radius m ≤ t - pos i ∧ t - pos i ≤ radius m at p
    change -radius m ≤ t - pos j ∧ t - pos j ≤ radius m at q
    unfold pos at p q
    let key := fun i => t - base i + radius m
    have eq : pack (2*side m) (e i).val (key i) = pack (2*side m) (e j).val (key j) := by
      unfold key base pack
      omega
    obtain ⟨l,_⟩ := pack_eq (by unfold key; omega) (by unfold key; omega) eq
    exact e.injective (Fin.ext (by omega))
  intro i
  have dbl : base i = 2 * (((e i).val : ℤ) * side m) := mul_left_comm _ _ _
  change (pos i + pos i + pos i) % 2 = paint (old i) % 2
  unfold pos
  omega

def occupied (m : ℕ) (v : Track) (A : Finset ℕ) (s : ℤ) :=
  A.image fun i => tile m s (v i)

structure Layout (m : ℕ) (v : Track) (A : Finset ℕ) where
  shift : ℤ
  deep : ∀ i ∈ A, Inside (radius m - 1) (v i - tile m shift (v i))
  bank : Bank (occupied m v A shift) (radius m) (span m)
  parity : ∀ i, paint (bank.center i) % 2 = paint i.val % 2

namespace Layout

variable {m : ℕ} {v : Track} {A : Finset ℕ} (L : Layout m v A)

theorem exists_of_card (v : Track) (h : A.card ≤ m) : Nonempty (Layout m v A) := by
  obtain ⟨s,hs⟩ := offset v h
  have b : (occupied m v A s).card ≤ m := Finset.card_image_le.trans h
  obtain ⟨B,col⟩ := diagonal (I := occupied m v A s) (m := m) Subtype.val (by simpa)
  exact ⟨⟨s,hs,B,col⟩⟩

def home (i : ℕ) := tile m L.shift (v i)

def Active (i : ℕ) := L.home i ∈ occupied m v A L.shift

theorem active {i : ℕ} (h : i ∈ A) : L.Active i := Finset.mem_image.mpr ⟨i,h,rfl⟩

theorem nearby {i j : ℕ} (h : i ∈ A) (e : Step (v i) (v j)) :
    Inside (radius m) (v j - L.home i) := by
  intro d
  have p := L.deep i h d
  have q := e.bound d
  simp only [Pi.sub_apply,home] at *
  omega

theorem together {i j : ℕ} (h : Inside (radius m) (v j - L.home i)) :
    L.home j = L.home i := same_tile h

noncomputable def place (i : ℕ) :=
  if h : L.home i ∈ occupied m v A L.shift then
    v i - L.home i + L.bank.center ⟨L.home i,h⟩ else v i

theorem relative {i : ℕ} (h : L.Active i) :
    L.place i - L.bank.center ⟨L.home i,h⟩ = v i - L.home i := by
  unfold place
  unfold Active at h
  rw [dite_eq_left h,add_sub_cancel_right]

theorem place_parity (i : ℕ) : paint (L.place i) % 2 = paint (v i) % 2 := by
  unfold place
  split
  · rename_i h
    have eq := L.parity ⟨L.home i,h⟩
    simp only [paint,Pi.add_apply,Pi.sub_apply] at eq ⊢
    omega
  rfl

theorem landed {i : ℕ} (h : L.Active i) :
    Inside (radius m) (L.place i - L.bank.center ⟨L.home i,h⟩) := by
  rw [L.relative]
  exact tile_inside _ _ _

theorem protected_at {i : ℕ} (h : L.Active i) : L.place i ∈ L.bank.protectedSet :=
  ⟨_,L.landed h⟩

theorem inject {i j : ℕ} (h : L.Active i) (g : L.Active j) (e : L.place i = L.place j) :
    v i = v j := by
  have l := L.landed h
  rw [e] at l
  have t := L.bank.index_eq l (L.landed g)
  have q := L.relative h
  rw [e,t,L.relative g,show L.home i = L.home j from congrArg Subtype.val t] at q
  exact (sub_left_inj.mp q).symm

theorem preserves {i j : ℕ} (p : L.Active i) (eq : L.home j = L.home i)
    (a : Step (v i) (v j)) : Step (L.place i) (L.place j) := by
  have q : L.Active j := by unfold Active; rw [eq]; exact p
  have e : (⟨L.home j,q⟩ : occupied m v A L.shift) = ⟨L.home i,p⟩ := Subtype.ext eq
  have t := a.shift (-L.home i + L.bank.center ⟨L.home i,p⟩)
  unfold place
  unfold Active at p q
  rw [dite_eq_left p,dite_eq_left q,e,eq]
  simpa only [sub_eq_add_neg,add_assoc] using t

theorem retain {i j : ℕ} (h : i ∈ A) (a : Step (v i) (v j)) :
    Step (L.place i) (L.place j) :=
  L.preserves (L.active h) (L.together (L.nearby h a)) a

end Layout
end CubicHP.Ratio.Grid
