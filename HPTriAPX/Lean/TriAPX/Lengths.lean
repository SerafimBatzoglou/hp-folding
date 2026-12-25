module
public import TriAPX.Sectors
public import Mathlib.Data.Int.Interval

/-! Recover the lengths of the two row blocks and bound every other
block in this component by one. -/
@[expose] public section
namespace TriAPX
open Finset
variable {p l r : ℤ} {X : Finset Site} {e : Chart} {w : Word}
    {f : Fold w} {g : Site → Idx w}

theorem Rows.low (row : Rows X e p l r) (z : Site) :
    snap p l r z = (1,0) ↔ z.2 = 0 ∧ 1 ≤ z.1 ∧ z.1 ≤ p-2 := by
  have := row.right
  have := row.size
  unfold snap
  split_ifs <;> simp [Prod.ext_iff] <;> omega

theorem Rows.high (row : Rows X e p l r) (z : Site) :
    snap p l r z = (l+1,1) ↔ z.2 = 1 ∧ l+1 ≤ z.1 ∧ z.1 ≤ r-2 := by
  have := row.left
  have := row.size
  unfold snap
  split_ifs <;> simp [Prod.ext_iff] <;> omega

theorem Colours.sector (h : Colours f g) (cap : Isolated w)
    (c : Clean f.ports f.black X) (row : Rows X e p l r)
    {z : Site} (hz : z ∈ reps p l r) (hx : e.map z ∈ X) (y : Site) :
    e.map y ∈ (block w (g (e.map z))).image f.pos ↔
      rowSites p l r y ∧ snap p l r y = z := by
  have j : g (e.map z) ∈ f.heads X := by
    rw [← h.range cap c]
    exact mem_image_of_mem _ hx
  rw [h.fiber cap c j,mem_filter,row.mem,h.collapse cap c row y]
  exact and_congr_right fun hy => ⟨fun q =>
    h.separate cap c row (snap_mem hy) hz q,fun q => by rw [q]⟩

theorem Colours.lengths (h : Colours f g) (cap : Isolated w)
    (c : Clean f.ports f.black X) (row : Rows X e p l r)
    {z : Site} (hz : z ∈ reps p l r) (hx : e.map z ∈ X)
    (a b t : ℤ) (cond : ∀ y, rowSites p l r y ∧ snap p l r y = z ↔
        y.2 = t ∧ a ≤ y.1 ∧ y.1 ≤ b) :
    (block w (g (e.map z))).card = (b+1-a).toNat := by
  let φ := fun i : ℤ => e.map (i,t)
  have inj : Function.Injective φ := by
    intro i j eq
    exact congrArg Prod.fst (e.map.injective eq)
  have eq : (block w (g (e.map z))).image f.pos = (Icc a b).image φ := by
    ext v
    obtain ⟨y,rfl⟩ := e.map.surjective v
    rw [h.sector cap c row hz hx,cond,mem_image]
    constructor
    · rintro ⟨eq,lo,hi⟩
      exact ⟨y.1,mem_Icc.mpr ⟨lo,hi⟩,congrArg e.map (Prod.ext rfl eq.symm)⟩
    rintro ⟨i,hi,he⟩
    have eq := e.map.injective he
    subst y
    exact ⟨rfl,mem_Icc.mp hi⟩
  rw [← card_image_of_injective _ f.avoid,eq,card_image_of_injective _ inj,Int.card_Icc]

theorem Colours.other (h : Colours f g) (cap : Isolated w)
    (c : Clean f.ports f.black X) (row : Rows X e p l r)
    {j : Idx w} (hj : j ∈ f.heads X)
    (u : j ≠ g (e.map (1,0))) (v : j ≠ g (e.map (l+1,1))) :
    (block w j).card ≤ 1 := by
  have fixed (y : Site) (hy : g (e.map y) = j) : snap p l r y = y := by
    rw [h.collapse cap c row] at hy
    unfold snap at hy ⊢
    split_ifs at hy ⊢
    · exact (u hy.symm).elim
    · exact (v hy.symm).elim
    rfl
  rw [← card_image_of_injective _ f.avoid,h.fiber cap c hj,card_le_one]
  intro a ha b hb
  obtain ⟨x,rfl⟩ := e.map.surjective a
  obtain ⟨y,rfl⟩ := e.map.surjective b
  rw [mem_filter,row.mem] at ha hb
  have hx := snap_mem ha.1
  have hy := snap_mem hb.1
  rw [fixed x ha.2] at hx
  rw [fixed y hb.2] at hy
  exact congrArg e.map (h.separate cap c row hx hy (ha.2.trans hb.2.symm))

end TriAPX
