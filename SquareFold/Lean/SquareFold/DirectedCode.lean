module

public import SquareFold.DirectedOpening

/-! Classify a physical entry using the three same-center and
six switch letters. A pair of partners need not distinguish long
odd partner entries. A singleton needs that distinction for price. -/
@[expose] public section
namespace SquareFold.Directed
open Alignment Alignment.Match

def GapCode (D d : ℤ) : Prop :=
  0 < D ∧ D ≤ d ∧ d%2 = D%2 ∧ (D ≤ 2 → d = D)

variable {D E d e n : ℤ} {x y : Offer}

theorem GapCode.size (h : GapCode D d) : Drawing.Size D.natAbs d := by
  unfold GapCode at h
  exact ⟨by omega,by omega,by omega⟩

structure Code (x y : Offer) (d e D E : ℤ) : Prop where
  center : GapCode D d
  partner : GapCode E e
  allowed : label y.centerLeft D E (!y.singleton) ∈ inputs (side x)
  pay : y.charge ≤ price D E (!y.singleton)

theorem ordinary (same : x.centerLeft = y.centerLeft)
    (h : d%2 = 0 ∧ e%2 = 0 ∧ 4 ≤ d ∧ (if y.singleton then 4 else 2) ≤ e ∧
      y.charge ≤ startPrice y) : Code x y d e 4 (if e = 2 then 2 else 4) := by
  unfold startPrice at h
  refine ⟨by unfold GapCode; omega,?_,?_,?_⟩
  · unfold GapCode
    split_ifs at * <;> omega
  · rw [side,same]
    cases p : y.centerLeft <;> cases q : y.singleton <;> rw [q] at h <;>
      by_cases t : e = 2 <;> simp [inputs,t] at h ⊢
  unfold price
  cases q : y.singleton <;> rw [q] at h <;> simp at h ⊢ <;> omega

theorem changed (sw : x.centerLeft ≠ y.centerLeft)
    (h : d%2 = 1 ∧ e%2 = 1 ∧ 1 ≤ d ∧ 3 ≤ e ∧ y.charge ≤ switchPrice d e y) :
    Code x y d e (if d = 1 then 1 else 3)
      (if y.singleton ∧ e ≠ 3 then 5 else 3) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold GapCode
    split <;> omega
  · unfold GapCode
    split <;> omega
  · cases p : x.centerLeft <;> cases q : y.centerLeft <;> simp [p,q] at sw
    all_goals cases r : y.singleton <;> split_ifs <;> simp_all [inputs,side]
  unfold switchPrice at h
  unfold price
  cases q : y.singleton <;> rw [q] at h <;> simp at h ⊢ <;>
    split_ifs at * <;> omega

theorem encode (h : Entry n x y) : ∃ D E, Code x y (entryX n x y) (entryY n x y) D E := by
  simp only [Entry] at h
  split at h
  · exact ⟨_,_,ordinary ‹_› h⟩
  exact ⟨_,_,changed ‹_› h⟩

end SquareFold.Directed
