module

public import SquareFold.ArcBridge

/-! The head-to-head span includes a possible two-step partner.
The inner closing arc runs from the two *last* sites. -/
@[expose] public section
namespace SquareFold.Alignment
open Match Drawing.Opening

def inner (n : ℤ) (m : Offer) := span n m - width m
def outer (n : ℤ) (m : Offer) := n - span n m

structure Shape (n : ℤ) (m : Offer) : Prop where
  low : -n+5 ≤ m.center + m.tip
  high : m.center + m.tip ≤ n-5
  odd : (m.center + m.tip)%2 = 1
  price : m.charge ≤ 4
  exactEdges : edgesUsed m = incidence m.center m.tip m.singleton

variable {n : ℤ} {m : Offer}

theorem span_eq (n : ℤ) (m : Offer) :
    span n m = (if m.center+m.tip < width m then 0 else n) +
      width m - (m.center+m.tip) := by
  have q := heads m
  rw [span,liftBit,heads]
  split_ifs <;> omega

theorem Shape.span_bounds (h : Shape n m) : 0 < span n m ∧ span n m < n := by
  have a := h.low
  have b := h.high
  have c := h.odd
  rw [span_eq]
  unfold width
  split_ifs <;> omega

theorem Shape.overlap (h : Shape n m) (s : inner n m ≤ 0) :
    m.singleton = false ∧ m.center + m.tip = 1 ∧ edgesUsed m = 2 ∧ adjustedPrice m ≤ 0 := by
  have a := h.high
  have b := h.odd
  have c := h.price
  rw [inner,span_eq] at s
  have q : m.singleton = false ∧ m.center+m.tip = 1 := by
    unfold width at s
    cases g : m.singleton <;> simp only [g, Bool.false_eq_true,↓reduceIte] at s ⊢ <;>
      split_ifs at s <;> simp <;> omega
  have e : edgesUsed m = 2 := by
    rw [h.exactEdges,incidence,q.1]
    simp only [Bool.false_eq_true,↓reduceIte]
    have u := q.2
    unfold bond
    split_ifs <;> omega
  exact ⟨q.1,q.2,e,by rw [adjustedPrice,e]; omega⟩

theorem Shape.outer_one (h : Shape n m) (s : outer n m = 1) :
    m.center + m.tip = width m + 1 := by
  have a := h.low
  rw [outer,span_eq] at s
  unfold width at *
  split_ifs at * <;> omega

theorem Shape.inner_one (h : Shape n m) (s : inner n m = 1) :
    m.center + m.tip = -1 := by
  have a := h.high
  rw [inner,span_eq] at s
  split at s <;> omega

theorem Shape.losses (h : Shape n m) :
    loss (outer n m) + loss (inner n m) ≤ 2*edgesUsed m := by
  have a := h.outer_one
  have b := h.inner_one
  rw [h.exactEdges,incidence]
  unfold loss bond
  unfold width at a
  cases g : m.singleton <;> rw [g] at a <;> split_ifs at * <;> omega

end SquareFold.Alignment
