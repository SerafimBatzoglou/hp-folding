module

public import SquareHP.Fibres
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A missing face is counted once in each direction. A contour edge
    is counted at most once in total. -/
@[expose] public section
namespace SquareHP.Scan

structure Budget (F : Site → ℤ) (E : Finset Seam) (D : Box) (d : ℤ) : Prop where
  across : Across F E D
  pos : 0 < d
  wide : 3*d ≤ D.width
  tall : 3*d ≤ D.height
  small : d*((E.card:ℤ)-D.border) + 2*(emptyFaces F D).card < d^2

def extra (F : Site → ℤ) (E : Finset Seam) (D : Box) (d : ℤ) (b : Bool) (i : ℤ) :=
  price d (edges E b i) (holes F D b i) - 2*d

def sumExtra (F : Site → ℤ) (E : Finset Seam) (D : Box) (d : ℤ) (b : Bool) :=
  ∑ i ∈ levels D b, extra F E D d b i

def Good (F : Site → ℤ) (E : Finset Seam) (D : Box) (d : ℤ) (b : Bool) (i : ℤ) :=
  Clean (fun t => F (point b i t)) (edges E b i) (lo D (!b)) (hi D (!b)) d

namespace Budget
variable {F : Site → ℤ} {E : Finset Seam} {D : Box} {d : ℤ} (B : Budget F E D d)
include B

theorem span (b : Bool) : 3*d ≤ hi D b - lo D b := by
  cases b
  · exact B.wide
  · exact B.tall

theorem local_bound {b : Bool} {i : ℤ} (m : i ∈ levels D b) :
    0 ≤ extra F E D d b i ∧ (extra F E D d b i < d → Good F E D d b i) := by
  obtain ⟨u,v⟩ := (B.across.scan m).bound B.pos (B.span (!b))
  unfold extra
  exact ⟨by omega,fun h => v (by omega)⟩

theorem total (b : Bool) :
    0 ≤ sumExtra F E D d b ∧
    sumExtra F E D d b ≤
      d*(side E b).card + (emptyFaces F D).card - (hi D b-lo D b)*(2*d) := by
  constructor
  · exact Finset.sum_nonneg (fun _ h => (B.local_bound h).1)
  have edge : (∑ i ∈ levels D b, ((edges E b i).card : ℤ)) ≤ (side E b).card :=
    fibre_le (side E b) (levels D b) (fun e => proj b e.2) (fun e => proj (!b) e.2)
  have hole : (∑ i ∈ levels D b, ((holes F D b i).card : ℤ)) ≤ (emptyFaces F D).card :=
    fibre_le (emptyFaces F D) (levels D b) (proj b) (proj (!b))
  have card : ((levels D b).card : ℤ) = hi D b-lo D b := by
    have := B.span b
    have := B.pos
    exact Int.card_Ico_of_le _ _ (by omega)
  unfold sumExtra extra price
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,card]
  exact sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left edge B.pos.le) hole) le_rfl

theorem bound (b : Bool) : sumExtra F E D d b < d^2 := by
  have a := B.total false
  have c := B.total true
  have p : ((side E false).card : ℤ) + (side E true).card = E.card := by
    exact_mod_cast partition E
  have l := B.small
  unfold Box.border Box.width Box.height at l
  simp only [hi,lo,Bool.false_eq_true,↓reduceIte] at a c
  have u : sumExtra F E D d false + sumExtra F E D d true < d^2 := by
    linarith only [a.2,c.2,l,congrArg (d * ·) p]
  cases b <;> omega

theorem find (b : Bool) (x : ℤ) (l : lo D b ≤ x) (r : x+d ≤ hi D b) :
    ∃ i, x ≤ i ∧ i < x+d ∧ Good F E D d b i := by
  by_contra! no
  have h : Finset.Ico x (x+d) ⊆ levels D b := by
    intro i m
    obtain ⟨p,q⟩ := Finset.mem_Ico.mp m
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have high (i) (m : i ∈ Finset.Ico x (x+d)) : d ≤ extra F E D d b i := by
    obtain ⟨p,q⟩ := Finset.mem_Ico.mp m
    exact le_of_not_gt (fun e => no i p q ((B.local_bound (h m)).2 e))
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (f := extra F E D d b) h
    (fun _ m _ => (B.local_bound m).1)
  have low : (∑ _i ∈ Finset.Ico x (x+d), d) ≤ sumExtra F E D d b :=
    (Finset.sum_le_sum high).trans sub
  have := B.pos
  rw [Finset.sum_const,nsmul_eq_mul,Int.card_Ico_of_le _ _ (by omega),
    add_sub_cancel_left,← sq] at low
  exact (not_le_of_gt (B.bound b)) low

end Budget
end SquareHP.Scan
