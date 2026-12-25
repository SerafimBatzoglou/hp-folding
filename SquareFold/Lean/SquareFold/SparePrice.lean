module

public import SquareFold.SpareCredit

/-! Apply the second supplementary product without introducing
another loop over the fully marked double count. -/
@[expose] public section
namespace SquareFold.Units.Bonus
open Middle

theorem spare_payment (s t : Finset ℤ) {q y d : ℤ}
    (eq : q = (marks s t).card) (num : y = (pairs t).card)
    (hd : 0 ≤ d) (dense : q+2 ≤ y) :
    min d (8*(y-q-1)) * (((longBoth s t).card:ℤ)-1) ≤ 8*spare (longFloor s t) (freeFloor t s)+8 := by
  have u : ((longBoth s t).card:ℤ) ≤ longFloor s t := le_max_left _ _
  have v : y-q ≤ freeFloor t s := by
    apply le_max_of_le_right
    rw [marks_symm t s]
    omega
  have a := le_max_right 0 (longFloor s t * freeFloor t s-longFloor s t-freeFloor t s)
  have p : 0 ≤ min d (8*(y-q-1)) := by omega
  have g : 0 ≤ spare (longFloor s t) (freeFloor t s) := le_max_left _ _
  by_cases small : (longBoth s t).card ≤ 1
  · have := mul_nonpos_of_nonneg_of_nonpos p
      (show ((longBoth s t).card:ℤ)-1 ≤ 0 by omega)
    omega
  have e := mul_le_mul (show min d (8*(y-q-1)) ≤ 8*(freeFloor t s-1) by omega)
    (show ((longBoth s t).card:ℤ)-1 ≤ longFloor s t-1 by omega) (by omega) (by omega)
  unfold spare
  linarith only [e,a]

theorem first_paid (s t : Finset ℤ) {q y d : ℤ}
    (eq : q = (marks s t).card) (num : y = (pairs t).card)
    (hd : 0 ≤ d) (dense : q+2 ≤ y) :
    let p := matrix s t
    firstPayment d q y (p.A+p.n) ≤
      d*p.A + 8*spare (longFloor s t) (freeFloor t s) := by
  subst q
  intro p
  have pay : min d (8*(y-(marks s t).card-1))*(p.n-1) ≤
      8*spare (longFloor s t) (freeFloor t s)+8 :=
    spare_payment s t rfl num hd dense
  have z := mul_le_mul_of_nonneg_right (min_le_left d (8*(y-(marks s t).card-1))) p.ha
  have nf : p.n ≤ p.f := Int.ofNat_le.mpr (long_le _ _)
  have := p.sizeX
  have := p.ha
  have := p.hc
  have := p.hi
  apply max_le
  · apply le_trans (mul_le_mul_of_nonneg_left _ hd) (le_add_of_nonneg_right
      (mul_nonneg (by decide) (le_max_left _ _)))
    omega
  linarith only [z,pay]

theorem second_paid (s t : Finset ℤ) {q x k : ℤ}
    (eq : q = (marks s t).card) (num : x = (pairs s).card)
    (sing : k = 2*(count t:ℤ)-t.card) :
    let p := matrix s t
    k+3 ≤ p.B+p.m →
      2*(x-q+p.f)-3 ≤ spare (freeFloor s t) (longFloor t s) := by
  intro p le
  have a : x-q+p.f ≤ freeFloor s t := by rw [eq,num]; exact le_max_right _ _
  have b : 3 ≤ longFloor t s := by
    have : p.B+p.m-k ≤ longFloor t s := by rw [sing]; exact le_max_right _ _
    omega
  have c := spare_le (le_max_left _ _ : 0 ≤ freeFloor s t) (by decide : (0:ℤ) ≤ 3) le_rfl b
  have h : 2*freeFloor s t-3 ≤ spare (freeFloor s t) 3 := by unfold spare; omega
  exact le_trans (by omega : 2*(x-q+p.f)-3 ≤ 2*freeFloor s t-3) (h.trans c)

theorem spare_price (s t : Finset ℤ) {q x y k : ℤ}
    (eq : q = (marks s t).card) (num : y = (pairs t).card)
    (nx : x = (pairs s).card) (sing : k = 2*(count t:ℤ)-t.card)
    (big : 7 ≤ q) (dense : q+2 ≤ y) :
    let p := matrix s t
    spareCost q x y k (p.A+p.n) (p.B+p.m) ≤ 8*(p.credit + floorPrice s t) := by
  subst q
  intro p
  let q : ℤ := (marks s t).card
  let l := p.A+p.n
  let r := p.B+p.m
  have nf : p.n ≤ p.f := Int.ofNat_le.mpr (long_le _ _)
  have mg : p.m ≤ p.g := Int.ofNat_le.mpr (long_le _ _)
  have sx : 2*p.f+p.c+p.i+p.A = q := p.sizeX
  have sy : 2*p.g+p.d+p.j+p.B = q := p.sizeY
  have := p.hf
  have := p.hg
  have := p.hc
  have := p.hd
  have := p.hi
  have := p.hj
  have := p.hb
  have dx : 0 ≤ firstCoeff q l r-8 := by unfold firstCoeff l q; split <;> unfold q at sx <;> omega
  have dy : 0 ≤ 4*q-12-r := by unfold r q at *; omega
  have yb := mul_le_mul_of_nonneg_left (show max 0 (2*r-q) ≤ p.B by unfold r; omega) dy
  have a := first_paid s t (q := q) rfl num (show 0 ≤ firstCoeff q l r by omega) dense
  have c := first_paid s t (q := q) rfl num dx dense
  have z := p.residual
  have n : 0 ≤ spare (freeFloor s t) (longFloor t s) := le_max_left _ _
  have b := second_paid s t (q := q) rfl nx sing
  have zero : 0 ≤ max 0 (q-2*p.f-p.A-1) := le_max_left _ _
  have gain := le_max_right 0 (q-2*p.f-p.A-1)
  change spareCost q x y k l r ≤ _
  unfold spareCost floorPrice
  dsimp only
  split
  · rename_i enough
    have b' := b enough
    rw [← le_sub_iff_add_le',max_le_iff]
    unfold l r q at *
    constructor
    · linarith only [a,z,zero,n,yb]
    linarith only [c,z,b',gain,yb]
  unfold l r q at *
  linarith only [a,z,zero,n,yb]

end SquareFold.Units.Bonus
