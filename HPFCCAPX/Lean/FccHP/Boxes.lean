module

public import FccHP.Types
public import FccHP.Payment
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union

/-! Quantitative locality with the max-coordinate norm. -/
@[expose] public section
namespace FccHP

def band (r : ℕ) (x : ℤ) := Finset.Icc (x-r) (x+r)
def box (r : ℕ) (x : Site) :=
  band r x.1 ×ˢ (band r x.2.1 ×ˢ band r x.2.2)

theorem box_card (r : ℕ) (x : Site) : (box r x).card = (2*r+1)^3 := by
  have cb (a : ℤ) : (band r a).card = 2*r+1 := by
    rw [band,Int.card_Icc]
    omega
  rw [box,Finset.card_product,Finset.card_product,cb,cb,cb,pow_succ,pow_two,mul_assoc]

theorem box_refl (r : ℕ) (x : Site) : x ∈ box r x := by
  simp only [box,band,Finset.mem_product,Finset.mem_Icc]; omega

theorem box_symm {x y : Site} {r : ℕ} (h : x ∈ box r y) : y ∈ box r x := by
  simp only [box,band,Finset.mem_product,Finset.mem_Icc] at *
  omega

theorem box_mono {x y : Site} {r s : ℕ} (h : y ∈ box r x) (le : r ≤ s) : y ∈ box s x := by
  simp only [box,band,Finset.mem_product,Finset.mem_Icc] at *
  omega

theorem box_add {x y z : Site} {r s : ℕ} (h : y ∈ box r x) (g : z ∈ box s y) :
    z ∈ box (r+s) x := by
  simp only [box,band,Finset.mem_product,Finset.mem_Icc] at *
  omega

theorem adj_box {x y : Site} (a : Adj x y) : y ∈ box 1 x := by
  have unit : ∀ v ∈ dirs, v ∈ box 1 (0 : Site) := by decide
  have b := unit _ a
  simp only [box,band,Finset.mem_product,Finset.mem_Icc,Prod.fst_sub,Prod.snd_sub,
    Prod.fst_zero,Prod.snd_zero] at b ⊢
  omega

theorem thick_bound (r : ℕ) (E : Finset Site) :
    (E.biUnion (box r)).card ≤ E.card * (2*r+1)^3 := by
  have bd := Finset.card_biUnion_le (s := E) (t := box r)
  simpa only [box_card, Finset.sum_const, nsmul_eq_mul,Nat.cast_id] using bd

theorem along_box {v : Site} (a : v ∈ dirs) (x : Site) (n : ℕ) : x+n • v ∈ box n x := by
  induction n with
  | zero => rw [zero_nsmul,add_zero]; exact box_refl _ _
  | succ n ih =>
    rw [succ_nsmul,← add_assoc]
    exact box_add ih (adj_box (adj_add a _))

namespace Fold
variable {w : Word} (f : Fold w)

def Clean (r : ℕ) (x : Site) := ∀ y ∈ box r x, f.Good y
def badZone (r : ℕ) := f.bad.biUnion (box r)

theorem zone_bound (r : ℕ) :
    (f.badZone r).card ≤ f.deficit * (2*r+1)^3 :=
  (thick_bound r _).trans (Nat.mul_le_mul_right _ f.bad_bound)

variable {f} {x y : Site} {r s : ℕ}

theorem away_clean (h : x ∉ f.badZone r) : f.Clean r x := by
  intro y h'
  exact f.good_of_not_bad (fun b => h (Finset.mem_biUnion.mpr ⟨y,b,box_symm h'⟩))

theorem Clean.here (h : f.Clean r x) : f.Good x := h _ (box_refl _ _)

theorem Clean.shrink (h : f.Clean r x) (le : s ≤ r) : f.Clean s x :=
  fun _ z => h _ (box_mono z le)

theorem Clean.shift (h : f.Clean r x) {n : ℕ} (a : y ∈ box n x)
    (le : n+s ≤ r := by omega) : f.Clean s y :=
  fun _ z => h _ (box_mono (box_add a z) le)

theorem Clean.at_touch (h : f.Clean r x) (a : Touch x y)
    (le : s+1 ≤ r := by omega) : f.Clean s y := by
  rcases a with rfl|e
  · exact h.shrink (by omega)
  · exact h.shift (adj_box e) (by omega)

theorem Clean.clear (h : f.Clean r x) (le : 2 ≤ r := by omega) : f.Clear x := by
  intro a u b v
  exact ((h.at_touch (s := 1) u).at_touch (s := 0) v).here

end Fold
end FccHP
