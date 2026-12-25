module

public import SquareFold.LinkScan
public import SquareFold.DualCutPrice
public import SquareFold.ReadingChoice

/-! Under the perfect-pairing guard, charge a strict edge-count
saving against the same long-double variable used in the product. -/
@[expose] public section
namespace SquareFold.Middle.Matrix
variable {q : ℤ} (p : Matrix q)

theorem tilted_bill :
    tiltedBill q (p.A+p.n) (p.B+p.m) p.n p.m p.f p.g ≤ p.credit := by
  let l := p.A+p.n
  let r := p.B+p.m
  let I := p.c+p.i
  let J := p.d+p.j
  have c : p.c ≤ min r I := le_min p.forceY (le_add_of_nonneg_right p.hi)
  have d : p.d ≤ min l J := le_min p.forceX (le_add_of_nonneg_right p.hj)
  have a := corner_min (a := r-J) (b := l-I-3) p.hc p.hd c d
  have b := corner_min (a := r-J+1) (b := l-I-4) p.hc p.hd c d
  have i : p.i ≤ p.z+p.singles := by unfold singles; omega
  have j : p.j ≤ p.z+p.singles := by unfold singles; omega
  have dual : p.f+p.c-p.g-p.B-p.d ≤ 0 := by
    have := p.sizeX
    have := p.sizeY
    have := p.pairedX
    have := p.singleX
    omega
  have k := p.charge_full
  unfold product second at k
  have x : q-2*p.f-p.A = I := by have := p.sizeX; unfold I; omega
  have y : q-2*p.g-p.B = J := by have := p.sizeY; unfold J; omega
  unfold tiltedBill
  simp only [add_sub_cancel_right,x,y]
  rw [add_max]
  unfold l r I J at *
  exact max_le (by linarith only [a,i,k,dual]) (by linarith only [b,j,k,dual])

end SquareFold.Middle.Matrix

namespace SquareFold.Units.Bonus
open Middle

theorem link_price (s t : Finset ℤ) {q x y k : ℤ}
    (eq : q = (marks s t).card) (num : y = (pairs t).card)
    (nx : x = (pairs s).card) (sing : k = 2*(count t:ℤ)-t.card) :
    let p := matrix s t
    0 ≤ p.g ∧ p.g ≤ min x (min (q-(p.A+p.n)) (q/2)) ∧
    linkTrial q x y k (p.A+p.n) (p.B+p.m) p.g ≤ p.credit+supplement s t +
      edgeSaving k x p.g (longD s t).card := by
  subst q
  intro p
  let q : ℤ := (marks s t).card
  let l := p.A+p.n
  let r := p.B+p.m
  let u : ℤ := (longD s t).card
  have a : p.n ≤ u := Int.ofNat_le.mpr (Finset.card_le_card (longBoth_sub s t))
  have b : u ≤ x := by rw [nx]; exact Int.ofNat_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
  have f : p.f ≤ x := by
    rw [nx]
    exact Int.ofNat_le.mpr (Finset.card_le_card (show both s t ⊆ pairs s from
      fun _ h => (Finset.mem_filter.mp h).2.1))
  have g : p.g ≤ x := by rw [nx]; exact Int.ofNat_le.mpr (both_matching s t)
  have c : p.f ≤ q-r := both_opposite s t
  have d : p.g ≤ q-l := by
    have bound := both_opposite t s
    rw [marks_symm t s] at bound
    exact bound
  have nf : p.n ≤ p.f := Int.ofNat_le.mpr (long_le _ _)
  have mg : p.m ≤ p.g := Int.ofNat_le.mpr (long_le _ _)
  have sx : 2*p.f+p.c+p.i+p.A = q := p.sizeX
  have sy : 2*p.g+p.d+p.j+p.B = q := p.sizeY
  have := p.ha
  have := p.hb
  have := p.hi
  have := p.hj
  have := p.hc
  have := p.hd
  unfold l r q at *
  have up : u ≤ x-((marks s t).card:ℤ)+p.f+(p.A+p.n) := by
    rw [nx]
    exact long_capacity s t
  refine ⟨p.hg,by omega,?_⟩
  unfold linkTrial
  dsimp only
  refine le_trans (leastTo_le (j := p.n) p.hn (by omega)) ?_
  refine le_trans (leastOver_le (j := p.f) (by omega) (by omega)) ?_
  refine le_trans (leastOver_le (j := p.m) (by have := p.hm; omega) (by omega)) ?_
  split
  · omega
  rw [add_assoc p.credit]
  apply add_le_add (max_le p.dual_bill p.tilted_bill)
  refine le_trans (leastOver_le (j := u) a (by omega)) ?_
  exact add_le_add (corner_extra s t rfl num nx sing) le_rfl

end SquareFold.Units.Bonus

namespace SquareFold.Units
open SquareHP Middle
variable {w : Word} {s t : Finset (Idx w)} {W v m : ℤ}

theorem link_reading (s t : Finset (Idx w)) :
    ∃ rev, most s t = population s t rev ∧
      2*((edges s t).card:ℤ) +
        edgeSaving (2*(units t:ℤ)-t.card) (s.card-units s) (fullY s t rev)
          (Bonus.longD (X rev s) (Y rev t)).card ≤ 4*most s t := by
  obtain ⟨r,eq,strict⟩ := choose_reading s t
  refine ⟨r,eq,?_⟩
  unfold edgeSaving
  split
  · rename_i h
    have := strict h.1 h.2
    omega
  have := total_most s t
  omega

end SquareFold.Units
