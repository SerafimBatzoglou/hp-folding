module

public import SquareFold.PriorOpening

/-! Encode entries relative to the new center. Unrestored offers
reuse the previous code. A restoration shortens only the incoming
center gap, retaining its parity. -/
@[expose] public section
namespace SquareFold.Prior
open Alignment Alignment.Match
open SquareFold.Directed (side GapCode)

variable {g : Gains} {x y : Offer} {n d e : ℤ}

structure Code (n : ℤ) (g : Gains) (x y : Offer) (D E v : ℤ) : Prop where
  center : GapCode D (entryX n x y-back g y)
  partner : GapCode E (entryY n x y)
  allowed : feed g y D E v ∈ inputs (side x) (!x.singleton)
  pay : full g y ≤ v

theorem ordinary {f : Replay.Feed} (h : f ∈ Directed.inputs (side x)) :
    f ∈ inputs (side x) (!x.singleton) := by
  cases a : x.centerLeft <;> cases b : x.singleton <;>
    simp [side,a,Directed.inputs] at h <;> simp only [side,a,↓reduceIte,Bool.false_eq_true] <;>
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem unshifted (h : Entry n x y) (no : ¬ 0 < g y) : ∃ D E v, Code n g x y D E v := by
  obtain ⟨D,E,c⟩ := Directed.encode h
  refine ⟨D,E,Directed.price D E (!y.singleton),⟨?_,c.partner,?_,?_⟩⟩
  · simpa [back,useX,no] using c.center
  · have eq : feed g y D E (Directed.price D E (!y.singleton)) =
        Directed.label y.centerLeft D E (!y.singleton) := by
      simp [feed,label,useX,no,arm,Directed.label]
    rw [eq]
    exact ordinary c.allowed
  unfold full
  have := c.pay
  omega

def ev (d : ℤ) : ℤ := if d = 2 then 2 else 4
def od (d : ℤ) : ℤ := if d = 1 then 1 else 3

theorem even_gap (a : 2 ≤ d) (b : d%2 = 0) : GapCode (ev d) d := by
  unfold ev GapCode
  split <;> omega

theorem odd_gap (a : 1 ≤ d) (b : d%2 = 1) : GapCode (od d) d := by
  unfold od GapCode
  split <;> omega

theorem same_double (sameSide : x.centerLeft = y.centerLeft) (pos : 0 < g y)
    (dbl : y.singleton = false) (d e : ℤ) :
    feed g y (ev d) (ev e) (if x.singleton then 5 else 6) ∈ inputs (side x) (!x.singleton) := by
  simp only [side,sameSide,feed,useX,decide_eq_true pos,dbl,ev]
  cases t : y.centerLeft <;> cases u : x.singleton <;> split_ifs <;> first | decide | contradiction

theorem same_single (sameSide : x.centerLeft = y.centerLeft) (pos : 0 < g y)
    (one : y.singleton = true) (old : x.singleton = false) (d : ℤ) :
    feed g y (ev d) 4 4 ∈ inputs (side x) (!x.singleton) := by
  simp only [side,sameSide,feed,useX,decide_eq_true pos,one,old,ev]
  cases t : y.centerLeft <;> split_ifs <;> first | decide | contradiction

theorem switched (different : x.centerLeft ≠ y.centerLeft) (pos : 0 < g y)
    (dbl : y.singleton = false) (d : ℤ) :
    feed g y (od d) 3 5 ∈ inputs (side x) (!x.singleton) := by
  simp only [side,feed,useX,decide_eq_true pos,dbl,od]
  cases s : x.centerLeft <;> cases t : y.centerLeft <;> simp [s,t] at different
  all_goals cases u : x.singleton <;> split_ifs <;> first | decide | contradiction

end SquareFold.Prior
