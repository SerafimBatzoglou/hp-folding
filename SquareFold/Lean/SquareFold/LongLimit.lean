module

public import SquareFold.FreeSearch

/-! The mixed product pays for long first-only X units. The new
free product pays for long fully marked X doubles. Together they
control the actual Y isolation count in the larger reading. -/
@[expose] public section
namespace SquareFold.Middle

def slope (q y : ℤ) := min (3*q-20) (8*(y-q-1))

def longLimit (q y J : ℤ) := 1 + (4*(24*q-3*J-q^2-q)+8)/slope q y

end SquareFold.Middle

namespace SquareFold.Units
open SquareHP Middle Large

namespace Bonus

theorem slope_payment (s t : Finset ℤ) {q y : ℤ}
    (eq : q = (marks s t).card) (num : y = (pairs t).card)
    (big : 7 ≤ q) (dense : q+2 ≤ y) :
    slope q y * (((longBoth s t).card:ℤ)-1) ≤ 8*floorPrice s t+8 := by
  have u : ((longBoth s t).card:ℤ) ≤ longFloor s t := le_max_left _ _
  have v : y-q ≤ freeFloor t s := by
    apply le_max_of_le_right
    rw [marks_symm t s]
    omega
  have a := le_max_right 0 (longFloor s t * freeFloor t s-longFloor s t-freeFloor t s)
  have b : 0 ≤ spare (freeFloor s t) (longFloor t s) := le_max_left _ _
  have p : 0 ≤ slope q y := by unfold slope; omega
  have g : 0 ≤ spare (longFloor s t) (freeFloor t s) := le_max_left _ _
  by_cases small : (longBoth s t).card ≤ 1
  · have := mul_nonpos_of_nonneg_of_nonpos p
      (show ((longBoth s t).card:ℤ)-1 ≤ 0 by omega)
    unfold floorPrice
    omega
  have e := mul_le_mul (show slope q y ≤ 8*(freeFloor t s-1) by unfold slope; omega)
    (show ((longBoth s t).card:ℤ)-1 ≤ longFloor s t-1 by omega) (by omega) (by omega)
  unfold floorPrice
  unfold spare at b ⊢
  linarith only [e,a,b]

theorem long_credit (s t : Finset ℤ) {q y : ℤ}
    (eq : q = (marks s t).card) (num : y = (pairs t).card)
    (big : 7 ≤ q) (dense : q+2 ≤ y) :
    let p := matrix s t
    4*(q^2+q) + slope q y * (p.A+p.n-1) ≤
      8*(p.credit + floorPrice s t)+24*(q-max (p.A+p.n) (p.B+p.m))+8 := by
  subst q
  intro p
  obtain ⟨a,b⟩ := p.exact_overlap (Int.ofNat_le.mpr (long_le _ _))
    (Int.ofNat_le.mpr (long_le _ _))
  have e : slope (marks s t).card y * (p.n-1) ≤ 8*floorPrice s t+8 :=
    slope_payment s t rfl num big dense
  have z := mul_le_mul_of_nonneg_right
    (show slope (marks s t).card y ≤ 3*(marks s t).card-20 by unfold slope; omega) p.ha
  have v := mul_nonneg (show (0:ℤ) ≤ 3*(marks s t).card-20 by omega) p.hb
  rcases max_choice (p.A+p.n) (p.B+p.m) with h|h
  · rw [h]
    linarith only [a,e,z,v]
  rw [h]
  linarith only [b,e,z,v]

end Bonus

variable {w : Word} {s t : Finset (Idx w)} {m W v : ℤ}

theorem CompletePrices.isolation (h : CompletePrices s t v) (d : Disjoint s t)
    (mp : 0 < m) (ms : m ≤ s.card) (mt : m ≤ t.card) (low : v < W) (size : W ≤ m)
    (big : 7 ≤ most s t) (dense : most s t + 2 ≤ (t.card:ℤ)-units t) :
    let q := most s t
    let J := j m s.card t.card (2*W-1) (units t) (units s)
    (t.card:ℤ)-q-longLimit q (t.card-units t) J ≤ (isolated t s).card := by
  intro q J
  obtain ⟨rev,e⟩ : ∃ rev, q = population s t rev := by
    rcases max_choice (population s t false) (population s t true) with a|a
    · exact ⟨false,a⟩
    exact ⟨true,a⟩
  let p := matrix (X rev s) (Y rev t)
  let y : ℤ := (t.card:ℤ)-units t
  have num : y = (pairs (Y rev t)).card := by
    have := pair_count (Y rev t)
    rw [Y_count,Y_card] at this
    unfold y
    omega
  have extra : 4*(q^2+q) + slope q y * (p.A+p.n-1) ≤
      8*floorCost s t rev+24*(q-max (p.A+p.n) (p.B+p.m))+8 :=
    Bonus.long_credit _ _ e num big dense
  have a : twiceCount s t = q-max (p.A+p.n) (p.B+p.m) := by
    rw [e]
    exact twice_eq s t rev
  rw [← a] at extra
  have z := h.budget d mp ms mt low size rev
  have u : ((edges s t).card:ℤ) ≤ 2*q := total_most s t
  have bound : p.A+p.n ≤ longLimit q y J := by
    unfold longLimit
    rw [add_comm (1:ℤ),← sub_le_iff_le_add,Int.le_ediv_iff_mul_le
      (show 0 < slope q y by unfold slope y q; omega),mul_comm]
    unfold J
    omega
  have i : p.A+p.n+(edges s t).card+(isolated t s).card = q+t.card := by
    rw [e]
    exact (degree_one rev s t).2
  unfold y at bound
  omega

end SquareFold.Units
