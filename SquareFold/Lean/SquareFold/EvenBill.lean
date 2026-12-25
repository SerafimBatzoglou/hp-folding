module

public import SquareFold.PairedBills

/-! Ordinary cuts lose one half contact to rounding only when their
grid contains a singleton against a singleton (FIVE, equation 2). -/
@[expose] public section
namespace SquareFold.Units
open SquareHP Large Cuts
variable {w : Word} (rev : Bool) (s t : Finset (Idx w))

def singletonTax (p : ℤ × ℤ) : ℤ :=
  (2-(massA rev s p.1:ℤ))*(2-(massB rev t p.2:ℤ))

theorem singleton_total :
    ∑ p ∈ grid rev s t, singletonTax rev s t p =
      (2*(units s:ℤ)-s.card)*(2*(units t:ℤ)-t.card) := by
  rw [grid,Finset.sum_product]
  simp only [singletonTax,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,← Nat.cast_sum,sumB,cardB,← Finset.sum_mul,sumA,cardA]
  ring

theorem even_price {v : ℤ} (h : runPrice rev s t v false) :
    ∀ c ∈ cuts (armA rev s) (armB rev t),
      bill (armA rev s) (armB rev t) (net rev s t (fun p => -singletonTax rev s t p))
        (insertion rev s t 2) c ≤ 2*v := by
  intro c m
  have a := cut_le rev s t false h c m
  have le : bill (armA rev s) (armB rev t)
      (net rev s t (fun p => -singletonTax rev s t p)) (insertion rev s t 2) c ≤ 2*v+1 := by
    apply le_trans _ a
    unfold bill
    apply add_le_add _ le_rfl
    apply Finset.sum_le_sum
    intro p _
    have z : 0 ≤ singletonTax rev s t p := by
      unfold singletonTax massA massB mass
      exact mul_nonneg (by split <;> omega) (by split <;> omega)
    change _ + -singletonTax rev s t p ≤ _ + (0:ℤ)
    omega
  have dvd : (2:ℤ) ∣ bill (armA rev s) (armB rev t)
      (net rev s t (fun p => -singletonTax rev s t p)) (insertion rev s t 2) c := by
    unfold bill
    apply dvd_add
    · apply Finset.dvd_sum
      intro p _
      refine ⟨(massA rev s p.1:ℤ)+massB rev t p.2-1-touches rev s t p,?_⟩
      simp only [net,price,singletonTax,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      ring
    apply Finset.dvd_sum
    intro p _
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
  omega

theorem even_bill {v : ℤ} (d : Disjoint s t) (h : runPrice rev s t v false) :
    2*(runPairs (lengthsX rev s t) (lengthsY rev s t):ℤ) +
      2*(lengthsX rev s t).length*((lengthsY rev s t).length:ℤ) +
      max 0 ((units s:ℤ)+units t-(2*(units s:ℤ)-s.card)*(2*(units t:ℤ)-t.card)) ≤ K s t v := by
  have a := average (apart_arms rev s t d) (even_price rev s t h)
  rw [← grid,net_sum,insertion_sum,size,cardA,cardB,Finset.sum_neg_distrib,singleton_total] at a
  rw [add_max,add_zero]
  refine max_le (ordinary_bill d h) ?_
  unfold K
  linarith only [a]

end SquareFold.Units
