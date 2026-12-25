module

public import SquareFold.CutSum
public import SquareFold.ProductBridge

/-! Only one reading is required for the two insertion bounds.
Select the larger of the two numerical credits, retaining the
matrix in each direction for the estimates downstream. -/
@[expose] public section
namespace SquareFold
open SquareHP
namespace Units

variable {w : Word} {s t : Finset (Idx w)} {v : ℤ}

def preferred (s t : Finset (Idx w)) := decide (cost s t false < cost s t true)

theorem dominates (s t : Finset (Idx w)) (rev : Bool) :
    cost s t rev ≤ cost s t (preferred s t) := by
  by_cases h : cost s t false < cost s t true
  · cases rev <;> simp only [preferred,decide_eq_true h] <;> omega
  cases rev <;> simp only [preferred,decide_eq_false h] <;> omega

structure Comparison (s t : Finset (Idx w)) (v : ℤ) where
  bonus : ℤ × ℤ → ℤ
  enough : cost s t (preferred s t) ≤ ∑ p ∈ grid (preferred s t) s t, bonus p
  ordinary : perCut (preferred s t) s t v 2 (fun _ => 0)
  marked : perCut (preferred s t) s t v (-1) bonus
  centers : Middle.v t.card (2*v+1) (units t) (units s) ≤
    4*min ((edges s t).card:ℤ) (t.card:ℤ)

def Comparison.products (h : Comparison s t v) (d : Disjoint s t)
    (hs : 0 < s.card) (ht : 0 < t.card) : Products s t v where
  xs := lengthsX (preferred s t) s t
  ys := lengthsY (preferred s t) s t
  totalX := (totalX _ _ _ ht).ge
  totalY := (totalY _ _ _ hs).ge
  insert := by
    have e := price_bound _ _ _ d h.ordinary
    rw [Finset.sum_const_zero,zero_add] at e
    exact e
  marked := by
    intro rev
    have e := price_bound _ _ _ d h.marked
    have le := (dominates s t rev).trans h.enough
    linarith only [le,e]
  centers := h.centers

theorem arms_disjoint (w : Word) (c : ℕ) : Disjoint (arms w c).1 (arms w c).2 := by
  have h : Disjoint (leftSites w c) (rightSites w c) :=
    (disjoint_side w (smallColor w)).mono (first_sub _ _) (first_sub _ _)
  unfold arms
  dsimp only
  split
  · exact h
  exact h.symm

def CutObligation {w : Word} (c : ℕ) (f : Fold w) (extra : Bool) : Prop :=
  let r := arms w c
  Nonempty (Comparison r.1 r.2 (score c f)) ∧
    (extra = true → Flag r.1 r.2 (score c f))

theorem obligation_of_cuts {c : ℕ} {f : Fold w} {extra : Bool}
    (fit : c ≤ cap w) (pos : 3 ≤ c) (h : CutObligation c f extra) :
    Obligation c f extra := by
  obtain ⟨⟨a⟩,flag⟩ := h
  obtain ⟨_,hs,ht,_⟩ := chosen fit
  exact ⟨⟨a.products (arms_disjoint w c) (by omega) (by omega)⟩,flag⟩

end Units

namespace Plans
variable {p : Plans}

def CutBounds (p : Plans) : Prop :=
  (∀ i : Fin 292, SquareFold.Middle.finer i = false →
    ∀ w, (entry i).1 ≤ cap w →
      let c := (entry i).1
      paid (p.middle w c) (selected w c) < (entry i).2 →
        Units.CutObligation c (p.middle w c)
          (SquareFold.Middle.extra i || SquareFold.Middle.directed i)) ∧
  (∀ w, 450 ≤ lo w → Units.CutObligation (cap w) (p.large w) false)

theorem common_of_cuts (h : p.CutBounds) : p.Common := by
  constructor
  · intro i group w fit _ short
    have := (SquareFold.Middle.entry_bounds i).1
    exact Units.obligation_of_cuts fit (by omega) (h.1 i group w fit short)
  intro w lo
  exact Units.obligation_of_cuts le_rfl (by unfold cap; omega) (h.2 w lo)

end Plans
end SquareFold
