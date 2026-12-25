module

public import HP3D.FlatSheet

/-! Ordinary transverse requests and moving both entrances by one
plane. X is the abscissa of the ordinary entrance. The two stations
are X+u and X in repair order, where u = 2*y-1. -/
@[expose] public section
namespace HP3D.Lower
open Grid FccHP Finset

def side (y : ℤ) := 2*y-1

def outside (s : Set Cell) := ∀ p ∈ s, p 1 ≠ 0 ∧ p 1 ≠ 1

theorem slot_outside (x y z : ℤ) : outside (slot x y z) := by
  rintro p ⟨_,_,e⟩
  omega

theorem outside.union {s t : Set Cell} (h : outside s) (k : outside t) : outside (s ∪ t) :=
  fun p e => e.elim (h p) (k p)

theorem outside.avoid {s : Set Cell} (h : outside s) {y : ℤ}
    (hy : y = 0 ∨ y = 1) (x z : ℤ) : pt x y z ∉ s := by
  intro e
  have f : y ≠ 0 ∧ y ≠ 1 := h _ e
  omega

def AtBoth (m n : ℕ) (p q : Cell) (s : Set Cell) :=
  Placed [m] (edgeZone p q s) p q n {site p,site q} ∧
  Placed [m] (edgeZone q p s) q p n {site q,site p}

variable {x y z u v b c : ℤ} {p q : Cell} {s t : Set Cell} {m n k : ℕ}

theorem AtBoth.flip (h : AtBoth m n p q s) : AtBoth m n q p s := h.symm

theorem AtBoth.mono (h : AtBoth m n p q s) (e : s ⊆ t) (a : n ≤ k) :
    AtBoth m k p q t :=
  ⟨h.1.mono (Set.insert_subset_insert (Set.insert_subset_insert e)) a (Subset.refl _),
    h.2.mono (Set.insert_subset_insert (Set.insert_subset_insert e)) a (Subset.refl _)⟩

theorem by_ports {k : ℤ} (hy : y = 0 ∨ y = 1) (l : 2 ≤ m)
    (h : Ports (tip u y b) (tip v y c) (out y))
    (i : Step (pt x y z) (tip u y b)) (j : Step (pt k y z) (tip v y c))
    (e : x ≠ k) :
    AtBoth m 5 (pt x y z) (pt k y z) (slot u y b ∪ slot v y c) := by
  have a : lanes (tip u y b) (tip v y c) (out y) ⊆ slot u y b ∪ slot v y c := by
    rintro _ (⟨r,rfl⟩|⟨r,rfl⟩)
    · exact .inl (in_slot _ _ _ hy r)
    exact .inr (in_slot _ _ _ hy r)
  have r : outside (slot u y b ∪ slot v y c) := (slot_outside _ _ _).union (slot_outside _ _ _)
  have ne : pt x y z ≠ pt k y z := fun f => e (congrFun f 0)
  have o := h.long i j.symm ne (fun w => r.avoid hy _ _ (a w))
    (fun w => r.avoid hy _ _ (a w)) _ l
  have d : lanes (tip v y c) (tip u y b) (out y) ⊆ slot u y b ∪ slot v y c := by
    rw [lanes,Set.union_comm]; exact a
  have f := h.flip.long j i.symm ne.symm (fun w => r.avoid hy _ _ (d w))
    (fun w => r.avoid hy _ _ (d w)) _ l
  have g : span [m] = m+1 := by simp [span,body]
  rw [← g] at o f
  exact ⟨endpoints _ (o.mono (Set.insert_subset_insert (Set.insert_subset_insert a)) le_rfl),
    endpoints _ (f.mono (Set.insert_subset_insert (Set.insert_subset_insert d)) le_rfl)⟩

theorem shift_ports (x z : ℤ) (hy : y = 0 ∨ y = 1) :
    Ports (tip x y z) (tip x y (z-side y)) (out y) := by
  refine ⟨?_,?_,.inr ?_,ray_apart 2 ?_ rfl⟩
  · rcases hy with rfl|rfl <;> unfold Step Adj <;> decide
  · rcases hy with rfl|rfl <;> simp [step_delta,tip,side] <;> decide
  · rcases hy with rfl|rfl <;> simp [step_delta,tip,side,out] <;> decide
  simp only [tip,pz,side]
  omega

theorem shifted_entry (x z : ℤ) (hy : y = 0 ∨ y = 1) :
    Step (pt x y z) (tip x y (z-side y)) := by
  rcases hy with rfl|rfl <;> simp [step_delta,tip,side] <;> decide

theorem transfer (x z : ℤ) (hy : y = 0 ∨ y = 1) (l : 2 ≤ m) :
    AtBoth m 5 (pt (x+side y) y z) (pt x y z)
      (slot x y z ∪ slot x y (z-side y)) := by
  apply by_ports hy l (shift_ports x z hy) _ (shifted_entry x z hy)
  · simp only [side]; omega
  rcases hy with rfl|rfl <;> simp [step_delta,tip,side] <;> decide

theorem lift_pair (x z : ℤ) (hy : y = 0 ∨ y = 1) (l : 2 ≤ m) :
    AtBoth m 5 (pt (x+side y) y z) (pt x y z)
      (slot (x+side y) y (z-side y) ∪ slot x y (z-side y)) := by
  refine by_ports hy l ?_ (shifted_entry _ z hy) (shifted_entry _ z hy) (by unfold side; omega)
  rcases hy with rfl|rfl
  · have e := slot_pair (x+side 0) 0 (z-side 0) (.inl rfl)
    rw [show x+side 0+1 = x by unfold side; omega] at e
    exact e
  exact (slot_pair x 1 (z-side 1) (.inr rfl)).flip

end HP3D.Lower
