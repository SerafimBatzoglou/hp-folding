module

public import SquareFold.EvenBill
public import SquareFold.SlotPrice
public import SquareFold.FreeBill

/-! Reserve a whole contact for each protected second credit.
Use the even part of both the product and the insertion bill. -/
@[expose] public section
namespace SquareFold.Units.Bonus
open Tag
variable {s t : Finset ℤ} {x y : ℤ}

theorem whole_credit (hx : x ∈ heads s) (hy : y ∈ heads t) (p : (x,y) ∈ secondCredit s t) :
    2 ≤ posted s t x y := by
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp p
  have f := twice_sub _ _ a
  unfold posted
  dsimp only
  split
  · rename_i g
    rw [terminal_one hx hy g.1 g.2]
    decide
  split
  · exact le_trans (by decide : (2:ℤ) ≤ 3) (table _ _).2.2.2.1
  split
  · rw [outside_full f b]
  exact (table _ _).2.2.1 (ordinary_two p)

def stamp (s t : Finset ℤ) := token (secondCredit s t)

theorem stamp_le (hx : x ∈ heads s) (hy : y ∈ heads t) :
    2*stamp s t (x,-1-y) ≤ posted s t x y := by
  simp only [stamp,token,common,sub_sub_cancel]
  split
  · simpa using whole_credit hx hy ‹_›
  have := posted_bound hx hy
  unfold points at this
  omega

theorem stamp_count (s t : Finset ℤ) :
    let p := matrix s t
    (((marks s t).card:ℤ)-(pairs s).card)*(p.B+p.m) - (marks s t).card ≤
      ∑ z ∈ heads s ×ˢ reflect (-1) (heads t), stamp s t z := by
  intro p
  have sub : secondCredit s t ⊆ heads s ×ˢ heads t :=
    (Finset.sdiff_subset.trans (twice_sub _ _)).trans
      (Finset.product_subset_product (firsts_sub _ _) (firsts_sub _ _))
  rw [stamp,tally _ _ sub]
  have n : p.n ≤ (longD s t).card := Int.ofNat_le.mpr (Finset.card_le_card (longBoth_sub s t))
  have m : p.m ≤ p.g := Int.ofNat_le.mpr (long_le t s)
  have cap : (longD s t).card ≤ (pairs s).card - ((marks s t).card:ℤ) + p.f + (p.A+p.n) :=
    long_capacity s t
  have a := mul_le_mul_of_nonneg_right
    (show ((marks s t).card:ℤ)-(pairs s).card ≤ p.f+p.A by omega) (add_nonneg p.hb p.hm)
  have b := mul_le_mul_of_nonneg_left (add_le_add_right m p.B) (add_nonneg p.hf p.ha)
  have z : 0 ≤ p.h := by change 0 ≤ ((mixedPair s t).card:ℤ); omega
  have lim : p.firstFirst+min p.stops (min (p.f-p.n) (p.g-p.m)) ≤ (marks s t).card := by
    unfold Middle.Matrix.firstFirst
    have := p.pairedY
    have := p.hn
    have := p.hi
    omega
  have r := p.sizeY
  have h : (p.f+p.A)*(p.B+p.g) ≤ p.f*p.g+p.second := by
    unfold Middle.Matrix.second
    linarith only [congrArg (fun z => p.A*z) r,mul_nonneg p.ha p.hd,mul_nonneg p.hc p.hb,
      mul_nonneg p.hn p.hd,mul_nonneg p.hc p.hm]
  have k := second_bound s t
  change max 0 (p.f*p.g+p.second-p.firstFirst-min p.stops (min (p.f-p.n) (p.g-p.m))) ≤ _ at k
  omega

end SquareFold.Units.Bonus

namespace SquareFold.Units
open SquareHP Large Cuts
variable {w : Word} (rev : Bool) (s t : Finset (Idx w))

def rounded (p : ℤ × ℤ) :=
  2*Bonus.stamp (X rev s) (Y rev t) p - singletonTax rev s t p

theorem rounded_price {v : ℤ} (h : runPrice rev s t v true) :
    ∀ c ∈ cuts (armA rev s) (armB rev t),
      bill (armA rev s) (armB rev t) (net rev s t (rounded rev s t))
        (insertion rev s t (-2)) c ≤ 2*v := by
  intro c m
  have le : bill (armA rev s) (armB rev t)
      (net rev s t (rounded rev s t)) (insertion rev s t (-2)) c ≤ 2*v+1 := by
    apply le_trans _ (h c m)
    unfold bill
    apply add_le_add
    · apply Finset.sum_le_sum
      intro p hp
      have mem : p ∈ grid rev s t := (Finset.mem_filter.mp hp).1
      apply le_trans _ (posted_price p mem)
      apply add_le_add le_rfl
      have z : 0 ≤ singletonTax rev s t p := by
        unfold singletonTax massA massB mass
        exact mul_nonneg (by split <;> omega) (by split <;> omega)
      refine le_trans (sub_le_self _ z) ?_
      obtain ⟨x,y⟩ := p
      obtain ⟨a,b⟩ := Finset.mem_product.mp mem
      change y ∈ reflect (-1) (heads (Y rev t)) at b
      obtain ⟨u,i,rfl⟩ := Finset.mem_image.mp b
      simp only [Bonus.actual,sub_sub_cancel]
      exact Bonus.stamp_le a i
    apply Finset.sum_le_sum
    intro p _
    simp only [insertion,↓reduceIte]
    omega
  have dvd : (2:ℤ) ∣ bill (armA rev s) (armB rev t)
      (net rev s t (rounded rev s t)) (insertion rev s t (-2)) c := by
    unfold bill
    apply dvd_add
    · apply Finset.dvd_sum
      intro p _
      refine ⟨(massA rev s p.1:ℤ)+massB rev t p.2-1-touches rev s t p+
        Bonus.stamp (X rev s) (Y rev t) p,?_⟩
      simp only [net,price,rounded,singletonTax,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      ring
    apply Finset.dvd_sum
    intro p _
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (by decide : (2:ℤ) ∣ -2) _)
  omega

theorem rounded_bill {v : ℤ} (d : Disjoint s t) (h : runPrice rev s t v true) :
    let q := population s t rev
    let p := matrix (X rev s) (Y rev t)
    2*((q-(s.card-units s))*(p.B+p.m)-q) + units s + units t -
      (2*(units s:ℤ)-s.card)*(2*(units t:ℤ)-t.card) +
      2*(runPairs (lengthsX rev s t) (lengthsY rev s t):ℤ) -
      2*(lengthsX rev s t).length*((lengthsY rev s t).length:ℤ) ≤ K s t v := by
  intro q p
  have a := average (apart_arms rev s t d) (rounded_price rev s t h)
  rw [← grid,net_sum,insertion_sum,size,cardA,cardB] at a
  unfold rounded at a
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,singleton_total] at a
  have z := Bonus.stamp_count (X rev s) (Y rev t)
  have e : ((pairs (X rev s)).card:ℤ) = s.card-units s := by
    have := pair_count (X rev s)
    rw [X_card,X_count] at this
    omega
  rw [e] at z
  unfold K
  change (q-(s.card-units s))*(p.B+p.m)-q ≤ ∑ i ∈ grid rev s t, Bonus.stamp (X rev s) (Y rev t) i at z
  linarith only [a,z]

end SquareFold.Units
