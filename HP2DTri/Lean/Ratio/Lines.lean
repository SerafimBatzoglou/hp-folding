module
public import Ratio.Grid
public import Mathlib.Data.Nat.Sqrt

/-! Count one outgoing boundary edge in each direction on every
occupied line. All scores and costs are integral. -/
@[expose] public section
namespace Ratio
open Finset

def outDir (X : Finset Site) (d : Site) :=
  (boundary X).filter fun e => e.2 = d

theorem line_count (X : Finset Site) (d : Site) (hd : d ∈ dirs) (f g : Site → ℤ)
    (along : ∀ p, f (p+d) = f p) (inc : ∀ p, g p < g (p+d)) :
    (X.image f).card ≤ (outDir X d).card := by
  have sub : X.image f ⊆ (outDir X d).image (fun e => f e.1) := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    let Y := X.filter fun q => f q = f p
    obtain ⟨q,hq,top⟩ := exists_max_image Y g ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
    obtain ⟨m,e⟩ := mem_filter.mp hq
    have out : q+d ∉ X := fun k => (inc q).not_ge
      (top _ (mem_filter.mpr ⟨k,(along q).trans e⟩))
    exact mem_image.mpr ⟨(q,d), mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨m,hd⟩,out⟩,rfl⟩, e⟩
  exact (card_le_card sub).trans card_image_le

theorem six_count (X : Finset Site) :
    2 * ((X.image Prod.fst).card + (X.image Prod.snd).card + (X.image diag).card) ≤
      (boundary X).card := by
  have all : (boundary X : Set (Site × Site)).MapsTo Prod.snd dirs :=
    fun _ h => (mem_product.mp (mem_filter.mp h).1).2
  have e : (boundary X).card = ∑ d ∈ dirs, (outDir X d).card :=
    card_eq_sum_card_fiberwise all
  simp [dirs] at e
  have a := line_count X (1,0) (by decide) Prod.snd Prod.fst (by simp) (by simp)
  have b := line_count X (-1,0) (by decide) Prod.snd (fun p => -p.1) (by simp) (by simp)
  have c := line_count X (0,1) (by decide) Prod.fst Prod.snd (by simp) (by simp)
  have d := line_count X (0,-1) (by decide) Prod.fst (fun p => -p.2) (by simp) (by simp)
  have f := line_count X (1,1) (by decide) diag Prod.fst (by simp [diag]) (by simp)
  have g := line_count X (-1,-1) (by decide) diag (fun p => -p.1) (by simp [diag]) (by simp)
  omega

def lineCost (t : ℕ) : ℕ := Nat.sqrt (12*t-4) + 1

theorem cost_lower (X : Finset Site) (ne : X.Nonempty) :
    2 * lineCost X.card ≤ (boundary X).card := by
  have n := card_pos.mpr ne
  have p := projection_bound X
  have s := six_count X
  have h := Nat.sqrt_le (12*X.card-4)
  unfold lineCost
  by_contra bad
  have le : (X.image Prod.fst).card + (X.image Prod.snd).card +
      (X.image diag).card ≤ Nat.sqrt (12*X.card-4) := by omega
  have := Nat.pow_le_pow_left le 2
  rw [sq, sq] at this
  rw [sq] at p
  omega

end Ratio
