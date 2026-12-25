module

public import SquareFold.PriorReading
public import SquareFold.FlagSingles

/-! S93 in doubled units. The sum over the two fixed priorities
avoids fractions. No arithmetic search over the number of early
doubles is required. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment SquareFold.Units

def bonus (k i j : ℤ) := max 0 (k-i) * max 0 (k-j) + i*j
def earlyBound (y l r p q : ℤ) := y*(p+q) + 4*max 0 (l-p)*max 0 (r-q)

theorem early_min {y l r p q : ℤ} (hy : 0 ≤ y) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ord : l ≤ r) : min (4*l*r) (y*l) ≤ earlyBound y l r p q := by
  unfold earlyBound
  by_cases a : l ≤ p+q
  · exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left a hy).trans
      (le_add_of_nonneg_right (by positivity)))
  have t : 4*r*(l-(p+q)) ≤ 4*max 0 (l-p)*max 0 (r-q) := by
    rw [max_eq_right (by omega : 0 ≤ l-p),max_eq_right (by omega : 0 ≤ r-q)]
    linarith only [mul_nonneg hq (show 0 ≤ r-l+p by omega)]
  rcases le_total (4*r) y with b|b
  · apply le_trans (min_le_left _ _)
    linarith only [t,mul_le_mul_of_nonneg_right b (add_nonneg hp hq)]
  apply le_trans (min_le_right _ _)
  linarith only [t,mul_le_mul_of_nonneg_right b (show 0 ≤ l-(p+q) by omega)]

def restored (x y k i j p q : ℤ) :=
  earlyBound y (max 0 (x-k-i)) (max 0 (x-k-j)) p q

theorem expense_le {x y k i j p q : ℤ} (hy : 0 ≤ y) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Middle.expense x y k (max i j) (min i j) ≤ 2*bonus k i j + restored x y k i j p q := by
  unfold Middle.expense bonus restored
  rcases le_total j i with a|a
  · rw [max_eq_left a,min_eq_right a]
    exact add_le_add_right (early_min hy hp hq (by omega)) _
  rw [max_eq_right a,min_eq_left a]
  have e := early_min (l := max 0 (x-k-j)) (r := max 0 (x-k-i)) hy hq hp (by omega)
  unfold earlyBound at e ⊢
  linarith only [e]

variable {w : Word} {A B : Finset (Idx w)}

def base (d : Disjoint A B) (h : units B < units A) (u : Bool) :=
  (reading d h false).adjusted (reading d h true) u

theorem lower (d : Disjoint A B) (h : units B < units A) (u : Bool) :
    Alignment.target (units A) (units B) B.card +
      bonus (2*(units B:ℤ)-B.card) (countFlags d h false) (countFlags d h true) ≤ base d h u := by
  obtain ⟨a,b,l⟩ := parameters d h false
  obtain ⟨c,e,r⟩ := parameters d h true
  have z := (reading d h false).strong_estimate (reading d h true) u
    (a.trans c.symm) (b.trans e.symm) (l.trans r.symm)
  unfold Reading.usable at z
  rw [a,b,l,e,r] at z
  unfold base countFlags bonus
  omega

end SquareFold.Prior
