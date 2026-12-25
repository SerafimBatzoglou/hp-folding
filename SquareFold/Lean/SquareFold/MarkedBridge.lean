module

public import SquareFold.MarkedBonus
public import SquareFold.CutBridge

/-! No choice of bonus function or numerical lower bound remains
among the hypotheses. Only the drawing comparisons are required
at the common requests. -/
@[expose] public section
namespace SquareFold
open SquareHP

namespace Units
variable {w : Word} {s t : Finset (Idx w)} {v : ℤ}

def rewards (s t : Finset (Idx w)) :=
  Bonus.award (X (preferred s t) s) (Y (preferred s t) t)

structure Prices (s t : Finset (Idx w)) (v : ℤ) : Prop where
  ordinary : perCut (preferred s t) s t v 2 (fun _ => 0)
  marked : perCut (preferred s t) s t v (-1) (rewards s t)
  centers : Middle.v t.card (2*v+1) (units t) (units s) ≤
    4*min ((edges s t).card:ℤ) (t.card:ℤ)

def Prices.comparison (h : Prices s t v) (d : Disjoint s t) : Comparison s t v where
  bonus := rewards s t
  enough := Bonus.enough _ _ (apart_arms _ _ _ d)
  ordinary := h.ordinary
  marked := h.marked
  centers := h.centers

def PriceObligation {w : Word} (c : ℕ) (f : Fold w) (extra : Bool) : Prop :=
  let r := arms w c
  Prices r.1 r.2 (score c f) ∧ (extra = true → Flag r.1 r.2 (score c f))

theorem cut_of_price {c : ℕ} {f : Fold w} {extra : Bool}
    (h : PriceObligation c f extra) : CutObligation c f extra :=
  ⟨⟨h.1.comparison (arms_disjoint w c)⟩,h.2⟩

end Units

namespace Plans
variable {p : Plans}

def PriceBounds (p : Plans) : Prop :=
  (∀ i : Fin 292, SquareFold.Middle.finer i = false →
    ∀ w, (entry i).1 ≤ cap w →
      let c := (entry i).1
      paid (p.middle w c) (selected w c) < (entry i).2 →
        Units.PriceObligation c (p.middle w c)
          (SquareFold.Middle.extra i || SquareFold.Middle.directed i)) ∧
  (∀ w, 450 ≤ lo w → Units.PriceObligation (cap w) (p.large w) false)

theorem cuts_of_prices (h : p.PriceBounds) : p.CutBounds :=
  ⟨fun i g w fit short => Units.cut_of_price (h.1 i g w fit short),
    fun w l => Units.cut_of_price (h.2 w l)⟩

end Plans
end SquareFold
