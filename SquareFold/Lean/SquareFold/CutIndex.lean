module

public import SquareFold.Assign
public import Mathlib.Data.Int.Interval

/-! A closed formula for the unique cut of an ordered pair. The
first arc has length |B|, even when |A| and |B| differ. -/
@[expose] public section
namespace SquareFold.Cuts

variable (A B : Finset ℤ)

def before (x : ℤ) : ℤ := (A.filter (· < x)).card
def rank (x : ℤ) := before A x + before B x
def size : ℤ := A.card + (B.card : ℤ)
def cuts := Finset.Ico 0 (size A B)

def raw (x y : ℤ) :=
  before A x + before B y + 1 - (if x < y then (B.card : ℤ) else 0)

def label (p : ℤ × ℤ) :=
  let j := raw A B p.1 p.2
  if j < 0 then j + size A B else j

/-- Lift any counter by one period for representatives before the cut. -/
def lift (c : ℤ) (R : Finset ℤ) (x : ℤ) :=
  before R x + if rank A B x < c then (R.card : ℤ) else 0

def pos (c x : ℤ) :=
  rank A B x + (if rank A B x < c then size A B else 0) - c

theorem cuts_card : (cuts A B).card = A.card + B.card := by
  rw [cuts,Int.card_Ico,size]
  omega

variable {A B} {x y c : ℤ}

theorem bounds (A : Finset ℤ) (x : ℤ) : 0 ≤ before A x ∧ before A x ≤ A.card := by
  have := Finset.card_filter_le A (· < x)
  unfold before
  omega

theorem mono (A : Finset ℤ) (h : x ≤ y) : before A x ≤ before A y := by
  apply Int.ofNat_le.mpr
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ e => lt_of_lt_of_le e h)

theorem strict (hx : x ∈ A) (h : x < y) : before A x < before A y := by
  apply Int.ofNat_lt.mpr
  apply Finset.card_lt_card
  have sub : A.filter (· < x) ⊆ A.filter (· < y) :=
    Finset.monotone_filter_right _ fun _ _ e => lt_trans e h
  exact (Finset.ssubset_iff_of_subset sub).mpr
    ⟨x,Finset.mem_filter.mpr ⟨hx,h⟩,by simp⟩

theorem below (hx : x ∈ A) : before A x < A.card := by
  have := strict hx (show x < x+1 by omega)
  have := bounds A (x+1)
  omega

theorem rank_bounds (hx : x ∈ A ∪ B) : 0 ≤ rank A B x ∧ rank A B x < size A B := by
  have := bounds A x
  have := bounds B x
  unfold rank size
  rcases Finset.mem_union.mp hx with h|h <;> have := below h <;> omega

theorem rank_lt (hx : x ∈ A ∪ B) (h : x < y) : rank A B x < rank A B y := by
  have := mono A h.le
  have := mono B h.le
  unfold rank
  rcases Finset.mem_union.mp hx with e|e <;> have := strict e h <;> omega

/-- Positions are zero-based from the cut, in the combined order.
The last identity makes the two within-arm orders opposite. -/
structure Fits (A B : Finset ℤ) (c x y : ℤ) : Prop where
  valid : c ∈ cuts A B
  left : 0 ≤ pos A B c x ∧ pos A B c x < B.card
  right : (B.card : ℤ) ≤ pos A B c y ∧ pos A B c y < size A B
  equal : lift A B c A x + lift A B c B y + 1 = c + B.card

theorem fits (d : Disjoint A B) (hx : x ∈ A) (hy : y ∈ B) :
    Fits A B (label A B (x,y)) x y := by
  have neq : x ≠ y := by rintro rfl; exact Finset.disjoint_left.mp d hx hy
  have := bounds A x
  have := bounds B y
  have := below hx
  have := below hy
  have := bounds B x
  have := bounds A y
  rcases lt_or_gt_of_ne neq with e|e
  · have := strict hx e
    have := mono B e.le
    constructor <;>
      simp only [cuts,Finset.mem_Ico,label,raw,e,↓reduceIte,pos,lift,rank,size] <;> omega
  have := strict hy e
  have := mono A e.le
  constructor <;>
    simp only [cuts,Finset.mem_Ico,label,raw,not_lt.mpr e.le,↓reduceIte,pos,lift,rank,size] <;>
    omega

end SquareFold.Cuts
