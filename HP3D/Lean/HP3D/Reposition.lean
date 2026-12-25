module

public import HP3D.Cascade

/-! Two gaps can move the middle H onto a specified tip. The
joint footprint excludes the vacated middle station entirely. -/
@[expose] public section
namespace HP3D.Lower
open Grid FccHP Finset

def Reposition (m n : ℕ) (p a q : Cell) (s : Set Cell) :=
  Placed [m,n] (edgeZone p q s) p q 10 {site p,site a,site q} ∧
  Placed [n,m] (edgeZone q p s) q p 10 {site q,site a,site p}

variable {p a b q : Cell} {s t : Set Cell} {m n i j : ℕ}

theorem reposition (l : AtBoth m i p a s) (r : AtBoth n j a q t)
    (v : i+j ≤ 10) (ne : p ≠ q) (u : p ∉ t) (w : q ∉ s)
    (g : ∀ z ∈ s, z ∉ t) (mem : a ∈ s ∪ t) :
    Reposition m n p a q (s ∪ t) := by
  have h : ∀ z ∈ edgeZone p a s, z ∈ edgeZone a q t → z = a := by
    intro z
    simp only [edgeZone,Set.mem_insert_iff]
    grind
  have k : ∀ z ∈ edgeZone q a t, z ∈ edgeZone a p s → z = a := by
    intro z d c
    unfold edgeZone at *
    rw [Set.insert_comm] at d c
    exact h z c d
  refine ⟨(l.1.append r.1 h).mono ?_ v ?_,(r.2.append l.2 k).mono ?_ (by omega) ?_⟩
  · intro z
    simp only [edgeZone,Set.mem_insert_iff,Set.mem_union] at mem ⊢
    grind
  · intro z; simp
  · intro z
    simp only [edgeZone,Set.mem_insert_iff,Set.mem_union] at mem ⊢
    grind
  intro z; simp

variable {x y z X Z : ℤ}

theorem in_pair (hy : y = 0 ∨ y = 1) :
    lanes (tip x y z) (tip X y Z) (out y) ⊆ slot x y z ∪ slot X y Z := by
  rintro _ (⟨k,rfl⟩|⟨k,rfl⟩)
  · exact .inl (in_slot _ _ _ hy k)
  exact .inr (in_slot _ _ _ hy k)

theorem pair_out (hy : y = 0 ∨ y = 1) :
    outside (lanes (tip x y z) (tip X y Z) (out y)) :=
  fun p h => ((slot_outside _ _ _).union (slot_outside _ _ _)) p (in_pair hy h)

def tall (x y z : ℤ) := slot x y z ∪ slot x y (z+side y)

theorem tall_out (x y z : ℤ) : outside (tall x y z) :=
  (slot_outside _ _ _).union (slot_outside _ _ _)

theorem tall_ports (x z : ℤ) (hy : y = 0 ∨ y = 1) :
    Ports (tip x y z) (tip x y (z+side y)) (out y) := by
  have e := (shift_ports x (z+side y) hy).flip
  rwa [add_sub_cancel_right] at e

theorem upstream (x z : ℤ) (hy : y = 0 ∨ y = 1) (hm : 2 ≤ m) (hn : 0 < n) :
    Reposition m n (pt (x+side y) y z) (tip (x-side y) y (z+side y)) (pt (x-side y) y z)
      (tall x y z ∪ tall (x-side y) y z) := by
  have u := side_ne hy
  have f := tall_ports x z hy
  have j := (oriented_ports x (z+side y) hy).adjacent.symm
  have g := f.two (prev_entry _ _ hy) j (fun e => slot_free _ _ _ _ _ _ hy
    (e.symm ▸ tip_slot _ _ hy)) (pair_out hy |>.avoid hy _ _) (by
      intro h
      rcases in_pair hy h with h|h <;> have := (slot_unique (tip_slot _ _ hy) h).1 <;>
        omega) hm
  have k := (tall_ports (x-side y) z hy).finish (same_entry _ _ hy)
    ((pair_out hy).avoid hy _ _) hn
  refine reposition (g.mono (in_pair hy) le_rfl) (k.flip.mono (in_pair hy) le_rfl)
    (by decide) (abscissa (by omega)) ((tall_out _ _ _).avoid hy _ _)
    ((tall_out _ _ _).avoid hy _ _) ?_ (.inr (.inr (tip_slot _ _ hy)))
  rintro p (e|e) (h|h) <;> have := (slot_unique e h).1 <;> omega

theorem vacant_single (x z : ℤ) (hy : y = 0 ∨ y = 1) :
    AtBoth 1 2 (pt x y z) (pt (x-side y) y z) {pt x y (z-side y)} := by
  refine AtBoth.via ?_ ?_ (abscissa (by have := side_ne hy; omega)) <;>
    rcases hy with rfl|rfl <;> simp [step_delta,side] <;> decide

theorem exchange_single (x z : ℤ) (hy : y = 0 ∨ y = 1) :
    AtBoth 1 2 (pt (x+side y) y (z-side y)) (pt x y (z-side y)) {pt x y z} := by
  refine AtBoth.via ?_ ?_ (abscissa (by have := side_ne hy; omega)) <;>
    rcases hy with rfl|rfl <;> simp [step_delta,side] <;> decide


/-- The second long uses either its horizontal spare at the next
position or a transverse one in the neighboring plane. -/
theorem exchange (x z : ℤ) (hy : y = 0 ∨ y = 1) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (h : (X = x-side y-side y ∧ Z = z) ∨ (X = x-side y ∧ Z = z-side y)) :
    Reposition m n (pt (x+side y) y z) (tip x y (z-side y)) (pt (x-side y) y z)
      ((slot x y z ∪ slot x y (z-side y)) ∪ (slot (x-side y) y z ∪ slot X y Z)) := by
  have u := side_ne hy
  have l := (shift_ports x z hy).finish (prev_entry _ _ hy)
    ((pair_out hy).avoid hy _ _) (show 0 < m by omega)
  have f : Ports (tip (x-side y) y z) (tip X y Z) (out y) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact oriented_ports _ _ hy
    exact shift_ports _ _ hy
  have i : Step (tip x y (z-side y)) (tip (x-side y) y z) := by
    rcases hy with rfl|rfl <;> simp [tip,side,step_delta] <;> decide
  have j : Step (pt (x-side y) y z) (tip X y Z) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have k := prev_entry (x-side y-side y) Z hy
      rwa [sub_add_cancel] at k
    exact shifted_entry _ _ hy
  have r := f.two i j (fun e => slot_free _ _ _ _ _ _ hy (e ▸ tip_slot _ _ hy))
    (by
      intro k
      rcases in_pair hy k with k|k <;> have := (slot_unique (tip_slot _ _ hy) k).1 <;>
        omega) ((pair_out hy).avoid hy _ _) hn
  refine reposition (l.mono (in_pair hy) le_rfl) (r.mono (in_pair hy) le_rfl)
    (by decide) (abscissa (by omega)) ?_ ?_ ?_ (.inl (.inr (tip_slot _ _ hy)))
  · rintro (q|q) <;> exact slot_free _ _ _ _ _ _ hy q
  · rintro (q|q) <;> exact slot_free _ _ _ _ _ _ hy q
  rintro p (e|e) (w|w) <;> have := (slot_unique e w).1 <;> omega

end HP3D.Lower
