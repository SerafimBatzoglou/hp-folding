module

public import CubicHP.Deficit
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union

/-! Quantitative locality with the max-coordinate norm. -/
@[expose] public section
namespace CubicHP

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

namespace Fold
variable {w : Word} (f : Fold w)

def Clean (r : ℕ) (x : Site) :=
  ∀ y ∈ box r x, f.Occupied y → f.Saturated y

variable {f} {x y : Site} {r s : ℕ}

theorem Clean.here (h : f.Clean r x) (o : f.Occupied x) : f.Saturated x :=
  h _ (box_refl ..) o

theorem Clean.at_adj (h : f.Clean r x) (a : Adj x y) (le : s+1 ≤ r := by omega) :
    f.Clean s y := by
  intro z hz
  exact h z (box_mono (box_add (adj_box a) hz) (by omega))

theorem Clean.move (h : f.Clean r x) {u : Site} (hu : u ∈ dirs)
    (le : s+1 ≤ r := by omega) : f.Clean s (x+u) := h.at_adj (adj_add hu x) le

def badZone (f : Fold w) (r : ℕ) := (f.deficient.image f.pos).biUnion (box r)

theorem away_clean (cap : Capped w) (h : x ∉ f.badZone r) : f.Clean r x := by
  rintro y hy ⟨i,hi,rfl⟩
  apply f.sat_of_clean cap hi
  exact fun d => h (Finset.mem_biUnion.mpr ⟨f.pos i,Finset.mem_image_of_mem _ d,box_symm hy⟩)

theorem zone_bound (f : Fold w) (cap : Capped w) (r : ℕ) :
    (f.badZone r).card ≤ f.deficit * (2*r+1)^3 :=
  (thick_bound r _).trans (Nat.mul_le_mul_right _
    (Finset.card_image_le.trans (f.deficient_bound cap)))

end Fold
end CubicHP
