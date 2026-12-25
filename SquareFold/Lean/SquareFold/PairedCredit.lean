module

public import SquareFold.UnequalRuns

/-! Retain both one-sided counts, including when the larger number
of flags occurs in the reading with fewer marks. -/
@[expose] public section
namespace SquareFold.Middle

def pairedSlope (q y : ℤ) := min (3*q-12) (8*(y-q-1))

def pairedCost (q y l r : ℤ) :=
  let d := 3*q-12
  4*(q^2-q)-8*(q-max l r) + (d * max 0 (2*r-q)) +
    max (d * max 0 (2*l-q)) (pairedSlope q y * (l-1)-8)

private theorem le_sq {x : ℤ} (h : 0 ≤ x) : x ≤ x^2 := by
  rcases h.eq_or_lt with rfl|lt
  · decide
  linarith only [mul_nonneg h (show 0 ≤ x-1 by omega)]

theorem Matrix.paired_credit {q : ℤ} (p : Matrix q) :
    4*(q^2-q)-8*(q-max (p.A+p.n) (p.B+p.m)) + (3*q-12)*(p.A+p.B) ≤ 8*p.credit := by
  have z : 0 ≤ p.singles := by unfold Matrix.singles; omega
  rcases max_choice (p.A+p.n) (p.B+p.m) with e|e <;> rw [e]
  · linarith only [p.surplus,p.charge_full,min_le_left (p.f-p.n) (p.g-p.m),
      p.sizeX,p.sizeY,p.hc,p.hi,p.hb,p.hz,z,le_sq p.hd,le_sq p.hc]
  linarith only [p.surplus,p.charge_full,min_le_right (p.f-p.n) (p.g-p.m),
    p.sizeX,p.sizeY,p.hd,p.hj,p.ha,p.hz,z,le_sq p.hc,le_sq p.hd]

end SquareFold.Middle
namespace SquareFold.Units.Bonus
open Middle

theorem paired_payment (s t : Finset ℤ) {q y : ℤ}
    (eq : q = (marks s t).card) (num : y = (pairs t).card)
    (big : 7 ≤ q) (dense : q+2 ≤ y) :
    pairedSlope q y * (((longBoth s t).card:ℤ)-1) ≤ 8*floorPrice s t+8 := by
  have u : ((longBoth s t).card:ℤ) ≤ longFloor s t := le_max_left _ _
  have v : y-q ≤ freeFloor t s := by
    apply le_max_of_le_right
    rw [marks_symm t s]
    omega
  have a := le_max_right 0 (longFloor s t * freeFloor t s-longFloor s t-freeFloor t s)
  have b : 0 ≤ spare (freeFloor s t) (longFloor t s) := le_max_left _ _
  have p : 0 ≤ pairedSlope q y := by unfold pairedSlope; omega
  have g : 0 ≤ spare (longFloor s t) (freeFloor t s) := le_max_left _ _
  by_cases small : (longBoth s t).card ≤ 1
  · have := mul_nonpos_of_nonneg_of_nonpos p
      (show ((longBoth s t).card:ℤ)-1 ≤ 0 by omega)
    unfold floorPrice
    omega
  have e := mul_le_mul (show pairedSlope q y ≤ 8*(freeFloor t s-1) by unfold pairedSlope; omega)
    (show ((longBoth s t).card:ℤ)-1 ≤ longFloor s t-1 by omega) (by omega) (by omega)
  unfold floorPrice
  unfold spare at b ⊢
  linarith only [e,a,b]

theorem paired (s t : Finset ℤ) {q y : ℤ}
    (eq : q = (marks s t).card) (num : y = (pairs t).card)
    (big : 7 ≤ q) (dense : q+2 ≤ y) :
    let p := matrix s t
    pairedCost q y (p.A+p.n) (p.B+p.m) ≤ 8*(p.credit + floorPrice s t) := by
  subst q
  intro p
  let q : ℤ := (marks s t).card
  have e : pairedSlope q y * (p.n-1) ≤ 8*floorPrice s t+8 :=
    paired_payment s t rfl num big dense
  have z := mul_le_mul_of_nonneg_right
    (show pairedSlope q y ≤ 3*q-12 by unfold pairedSlope; omega) p.ha
  have nf : p.n ≤ p.f := Int.ofNat_le.mpr (long_le _ _)
  have mg : p.m ≤ p.g := Int.ofNat_le.mpr (long_le _ _)
  have x : 2*p.f+p.c+p.i+p.A = q := p.sizeX
  have y' : 2*p.g+p.d+p.j+p.B = q := p.sizeY
  have := p.ha
  have := p.hb
  have := p.hc
  have := p.hd
  have := p.hi
  have := p.hj
  have dp : 0 ≤ 3*q-12 := by unfold q; omega
  have l := mul_le_mul_of_nonneg_left (show max 0 (2*(p.A+p.n)-q) ≤ p.A by omega) dp
  have r := mul_le_mul_of_nonneg_left (show max 0 (2*(p.B+p.m)-q) ≤ p.B by omega) dp
  have n : 0 ≤ floorPrice s t := by unfold floorPrice spare; omega
  have a := p.paired_credit
  change pairedCost q y _ _ ≤ _
  unfold pairedCost
  dsimp only
  rw [← le_sub_iff_add_le',max_le_iff]
  unfold q at *
  constructor
  · linarith only [a,l,r,n]
  linarith only [a,r,e,z]

end SquareFold.Units.Bonus
