module

public import SquareHP.Sublist

/-! Disjoint trimmed projections of all surviving frames. Columns
    unavailable to a free token or cover are counted exactly once. -/
@[expose] public section
namespace SquareHP.Strip

def Section.Trim (S : Section) (a : ℤ) := Finset.Ico (S.lo+a) (S.hi-a)
def Section.Frame (S : Section) (Z e : ℤ) :=
  30*Z ≤ S.radius ∧ 44*Z-e ≤ S.y ∧ S.y ≤ 56*Z+e

variable {ι : Type} {I D F : Finset ι} {n : ι → ℕ} {r : ι → ℕ → ℤ}
  {p : ι → ℕ → Site} {v : ι → Site} {Q Z e a : ℤ}
  {S : ι → Section} {width : ι → ℤ}

structure Frames (F I D : Finset ι) (S : ι → Section) (width : ι → ℤ)
    (n : ι → ℕ) (r : ι → ℕ → ℤ) (p : ι → ℕ → Site) (Q Z e : ℤ) : Prop where
  sub : F ⊆ I
  total : Q = (∑ i ∈ F, width i)+4000*Z
  bound : ∀ i ∈ F, width i ≤ 689*Z
  length : ∀ i ∈ F, i ∉ D → (S i).hi-(S i).lo = width i
  within : ∀ i ∈ F, i ∉ D → -e ≤ (S i).lo ∧ (S i).hi ≤ Q+e
  tall : ∀ i ∈ F, i ∉ D → (S i).Frame Z e
  cover : ∀ i ∈ F, i ∉ D → (S i).Covered (n i) (r i) (p i)

namespace Frames
variable (H : Frames F I D S width n r p Q Z e) (G : Packing I D n r p v Q Z e)
  (pos : 0 ≤ e) (small : 7*e < 2*Z) (large : 120*e < a)

include H G pos small large in
theorem disjoint {i k : ι} (m : i ∈ F) (h : i ∉ D) (u : k ∈ F) (w : k ∉ D) (ne : i ≠ k) :
    Disjoint ((S i).Trim a) ((S k).Trim a) := by
  apply Finset.disjoint_left.mpr
  intro x b c
  have t := Finset.mem_Ico.mp b
  have l := Finset.mem_Ico.mp c
  have g := G.overlap (H.sub m) h (H.sub u) w ne (H.cover i m h) (H.cover k u w) pos large
    (by unfold Section.Overlap; omega)
  have j := H.tall i m h
  have f := H.tall k u w
  unfold Section.Frame at j f
  unfold Section.Gap at g
  omega

variable [DecidableEq ι]

def kept (D : Finset ι) (S : ι → Section) (a : ℤ) (i : ι) : Finset ℤ :=
  if i ∈ D then ∅ else (S i).Trim a

def blank (F D : Finset ι) (S : ι → Section) (Q e a : ℤ) :=
  Finset.Ico (-e) (Q+e) \ F.biUnion (kept D S a)

include H G pos small large in
theorem filled_count :
    ((F.biUnion (kept D S a)).card:ℤ) = ∑ i ∈ F, ((kept D S a i).card:ℤ) := by
  have sep : (↑F : Set ι).PairwiseDisjoint (kept D S a) := by
    intro i m k u ne
    change Disjoint (kept D S a i) (kept D S a k)
    by_cases h : i ∈ D
    · simp [kept,h]
    by_cases w : k ∈ D
    · simp [kept,w]
    simp only [kept,ite_eq_right h,ite_eq_right w]
    exact H.disjoint G pos small large m h u w ne
  rw [Finset.card_biUnion sep,Nat.cast_sum]

include H in
theorem incl (ha : 0 ≤ a) : F.biUnion (kept D S a) ⊆ Finset.Ico (-e) (Q+e) := by
  intro x hx
  obtain ⟨i,m,u⟩ := Finset.mem_biUnion.mp hx
  by_cases h : i ∈ D
  · simp [kept,h] at u
  simp only [kept,ite_eq_right h,Section.Trim,Finset.mem_Ico] at u
  have := H.within i m h
  exact Finset.mem_Ico.mpr (by omega)

end Frames
end SquareHP.Strip
