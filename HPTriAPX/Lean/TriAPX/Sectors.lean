module
public import TriAPX.Colours

/-! The two open rows and the four corner sites account for exactly
six roots. The six-head count prevents any two sectors from merging. -/
@[expose] public section
namespace TriAPX
open Finset

theorem along {α : Type} {lo hi : ℤ} (g : ℤ → α)
    (step : ∀ a, lo ≤ a → a+1 ≤ hi → g a = g (a+1))
    (i : ℤ) (le : lo ≤ i ∧ i ≤ hi) : g i = g lo := by
  by_cases h : i = lo
  · rw [h]
  have t := step (i-1) (by omega) (by omega)
  rw [sub_add_cancel] at t
  exact t.symm.trans (along g step (i-1) (by omega))
termination_by (i-lo).toNat
decreasing_by omega

def reps (p l r : ℤ) : Finset Site :=
  {(0,0),(1,0),(p-1,0),(l,1),(l+1,1),(r-1,1)}

def snap (p l r : ℤ) (z : Site) : Site :=
  if z.2 = 0 ∧ 1 ≤ z.1 ∧ z.1 ≤ p-2 then (1,0)
  else if z.2 = 1 ∧ l+1 ≤ z.1 ∧ z.1 ≤ r-2 then (l+1,1)
  else z

variable {p l r : ℤ} {X : Finset Site} {e : Chart} {w : Word}
    {f : Fold w} {g : Site → Idx w}

theorem reps_bound (p l r : ℤ) : (reps p l r).card ≤ 6 := by
  unfold reps
  repeat' refine le_trans (card_insert_le _ _) (Nat.add_le_add_right ?_ 1)
  exact le_of_eq (card_singleton _)

theorem snap_mem {z : Site} (hz : rowSites p l r z) : snap p l r z ∈ reps p l r := by
  simp only [rowSites] at hz
  unfold snap
  split_ifs <;> simp [reps,Prod.ext_iff]; omega

theorem Colours.below (h : Colours f g) (cap : Isolated w)
    (c : Clean f.ports f.black X) (row : Rows X e p l r)
    {a : ℤ} (ha : 1 ≤ a ∧ a ≤ p-2) : g (e.map (a,0)) = g (e.map (1,0)) := by
  refine along (fun b => g (e.map (b,0))) ?_ a ha
  intro i lo hi
  have t := (f.external cap).subset c.sub
  apply h.same cap (z := e.map (i,-1))
    (c.sub ((row.mem _).mpr (by simp [rowSites]; omega)))
    (c.sub ((row.mem _).mpr (by simp [rowSites]; omega)))
  · simp [row.lower t (a := i) (by omega)]
  simp [row.lower t (a := i+1) (by omega)]

theorem Colours.above (h : Colours f g) (cap : Isolated w)
    (c : Clean f.ports f.black X) (row : Rows X e p l r)
    {a : ℤ} (ha : l+1 ≤ a ∧ a ≤ r-2) : g (e.map (a,1)) = g (e.map (l+1,1)) := by
  refine along (fun b => g (e.map (b,1))) ?_ a ha
  intro i lo hi
  have t := (f.external cap).subset c.sub
  apply h.same cap (z := e.map (i+1,2))
    (c.sub ((row.mem _).mpr (by simp [rowSites]; omega)))
    (c.sub ((row.mem _).mpr (by simp [rowSites]; omega)))
  · simp [row.upper t (a := i) (by omega)]
  simp [row.upper t (a := i+1) (by omega)]

theorem Colours.collapse (h : Colours f g) (cap : Isolated w)
    (c : Clean f.ports f.black X) (row : Rows X e p l r) (z : Site) :
    g (e.map z) = g (e.map (snap p l r z)) := by
  rcases z with ⟨a,b⟩
  unfold snap
  split_ifs with u v
  · obtain ⟨rfl,t⟩ := u
    exact h.below cap c row t
  · obtain ⟨rfl,t⟩ := v
    exact h.above cap c row t
  rfl

theorem Colours.separate (h : Colours f g) (cap : Isolated w)
    (c : Clean f.ports f.black X) (row : Rows X e p l r) :
    Set.InjOn (fun z => g (e.map z)) ↑(reps p l r) := by
  have sub : X.image g ⊆ (reps p l r).image (fun z => g (e.map z)) := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    obtain ⟨z,rfl⟩ := e.map.surjective x
    exact mem_image.mpr ⟨_,snap_mem ((row.mem _).mp hx),(h.collapse cap c row z).symm⟩
  have bd := card_le_card sub
  rw [h.range cap c,Fold.six_heads cap c] at bd
  exact card_image_iff.mp (le_antisymm card_image_le ((reps_bound p l r).trans bd))

end TriAPX
