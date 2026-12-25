module

public import SquareFold.PriorExpense
public import SquareFold.PriorPaid

/-! Sum the restored prices for the actual readings. State the
remaining geometric and counting obligations separately, with one
common witnessed score v for both priorities and all shifts. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment SquareFold.Units

variable {w : Word} {A B : Finset (Idx w)} (d : Disjoint A B) (h : units B < units A)

def plan (u : Bool) (k : ℕ) :=
  (reading d h false).offers (reading d h true) u k

def total (u : Bool) (f : Offer → ℤ) :=
  tally (List.range (units A)) fun k => tally (plan d h u k) f

theorem total_eq (u : Bool) (f : Offer → ℤ) :
    total d h u f = cross (reading d h false).cells (reading d h true).cells
      (fun x y => zeroOpt f (emit (reading d h false).single (reading d h true).single u x y)) := by
  have a := (parameters d h false).1
  have b := (parameters d h true).1
  have q := (reading d h false).offer_sum (reading d h true) u (a.trans b.symm) f
  rw [a] at q
  exact q

theorem charge_eq (u : Bool) : total d h u Match.charge = base d h u := by
  have a := (parameters d h false).1
  have b := (parameters d h true).1
  rw [base,Reading.adjusted_eq _ _ _ (a.trans b.symm),a]
  rfl

theorem net_eq (u : Bool) (g : Gains) :
    total d h u (net g) = base d h u + total d h u g - 2*total d h u (touches g) := by
  rw [← charge_eq]
  unfold total net full
  simp only [tally_sub,tally_add,tally_mul_left]

def lateMinimum (p q : ℤ) :=
  restored ((A.card:ℤ)-units A) ((B.card:ℤ)-units B) (2*(units B:ℤ)-B.card)
    (countFlags d h false) (countFlags d h true) p q

structure Counts (g : Bool → Gains) : Prop where
  gains : ∃ p q, 0 ≤ p ∧ 0 ≤ q ∧ lateMinimum d h p q ≤
    total d h false (g false) + total d h true (g true)
  caps : ∀ u, total d h u (touches (g u)) ≤ 2*((edges A B).card:ℤ) + ((A.card:ℤ)-units A)

def Paid (g : Bool → Gains) (v : ℤ) : Prop :=
  ∀ u k, k < units A → tally (plan d h u k) (net (g u)) ≤ 2*(2*v+1)

variable {d h} {g : Bool → Gains} {v : ℤ}

theorem Counts.upper (c : Counts d h g) (t : Paid d h g v) (u : Bool) :
    base d h u + total d h u (g u) ≤
      2*(units A:ℤ)*(2*v+1) + 4*(edges A B).card + 2*((A.card:ℤ)-units A) := by
  have a : total d h u (net (g u)) ≤ tally (List.range (units A)) (fun _ => 2*(2*v+1)) :=
    tally_mono fun k i => t u k (List.mem_range.mp i)
  rw [net_eq,tally_const,List.length_range] at a
  linarith only [a,c.caps u]

theorem Counts.directed (c : Counts d h g) (t : Paid d h g v) :
    let i := countFlags d h false
    let j := countFlags d h true
    2*(directedCost A B v - 4*(edges A B).card - 2*((A.card:ℤ)-units A)) +
      Middle.expense ((A.card:ℤ)-units A) ((B.card:ℤ)-units B) (2*(units B:ℤ)-B.card)
        (max i j) (min i j) ≤ 0 := by
  obtain ⟨p,q,hp,hq,z⟩ := c.gains
  have hy : 0 ≤ (B.card:ℤ)-units B := by have := (limits B).2; omega
  have y := expense_le (x := (A.card:ℤ)-units A) (k := 2*(units B:ℤ)-B.card)
    (i := countFlags d h false) (j := countFlags d h true) hy hp hq
  have l := lower d h false
  have r := lower d h true
  unfold Alignment.target at l r
  unfold lateMinimum at z
  dsimp only
  unfold directedCost Middle.v
  linarith only [l,r,y,z,c.upper t false,c.upper t true]

theorem flag_of_counts (s : Sides A B) (d : Disjoint A B) (p : Joint A B v)
    (a : ∀ h : units B < units A, ∃ g, Counts d h g ∧ Paid d h g v) : Flag A B v := by
  intro b
  have h : units B < units A := by omega
  obtain ⟨g,c,t⟩ := a h
  exact ⟨_,_,le_min (count_nonneg d h false) (count_nonneg d h true),
    (min_le_left _ _).trans (le_max_left _ _),obstruction s d h p,c.directed t⟩

end SquareFold.Prior
