module
public import TriAPX.RowAssignment

/-! Sum the extra lengths of physical crossings in any grid prefix.
Only the cells of this row's own tests contribute to the sum. -/
@[expose] public section
namespace TriAPX.Patch.Single.Assigned
open Formula Dimensions Finset RowClock
variable {A : Single} {a : Assignment A.v} {B : A.P.Program A.C} (D : A.Assigned a B)

def index (k : Fin B.n) := (A.cellAt a (D.u k)-1).toNat

theorem indexEq (k : Fin B.n) :
    (D.index k : ℤ)+1 = A.cellAt a (D.u k) ∧ D.index k < A.P.cells.toNat := by
  have := A.valid a (D.u k)
  unfold index
  omega

theorem before (i j : Fin B.n) :
    D.index i < D.index j ↔ (if B.r.forward then i < j else j < i) := by
  have g (k l : Fin B.n) (t : if B.r.forward then k < l else l < k) :
      D.index k < D.index l := by
    have v := B.order k l t
    have x := (D.indexEq k).1
    have y := (D.indexEq l).1
    rw [D.cell] at x y
    omega
  refine ⟨fun h => ?_,g i j⟩
  by_contra bad
  have ne : i ≠ j := fun e => (ne_of_lt h) (congrArg D.index e)
  have lt : if B.r.forward then j < i else i < j := by split_ifs at bad ⊢ <;> omega
  exact (g j i lt).asymm h

theorem injective : Function.Injective D.index := by
  intro i j h
  have t := D.before i j
  have u := D.before j i
  split_ifs at t u <;> omega

theorem fee (i : Fin B.n) :
    A.fee a B.r ((D.index i : ℤ)+1) = Lane.excess A.P (C := A.C) (B.x i) := by
  rw [(D.indexEq i).1,←D.disk i]
  exact A.charge a B.r _ (u := D.u i) ⟨D.row i,rfl⟩

theorem sum (s : Finset (Fin B.n)) (n : ℕ) (h : ∀ i, i ∈ s ↔ D.index i < n) :
    A.fees a B.r n = ∑ i ∈ s, Lane.excess A.P (C := A.C) (B.x i) := by
  have sub : s.image D.index ⊆ range n := by
    intro k t
    obtain ⟨i,p,rfl⟩ := mem_image.mp t
    exact mem_range.mpr ((h i).mp p)
  have z (k : ℕ) (l : k ∈ range n) (g : k ∉ s.image D.index) :
      A.fee a B.r ((k : ℤ)+1) = 0 := by
    apply A.free
    rintro ⟨w,t⟩
    obtain ⟨i,e⟩ := D.complete w t.1
    have eq := (D.indexEq i).1
    rw [e,t.2] at eq
    have y : D.index i = k := by omega
    exact g (mem_image.mpr ⟨i,(h i).mpr (y.trans_lt (mem_range.mp l)),y⟩)
  unfold fees
  rw [←sum_subset sub z,sum_image D.injective.injOn]
  exact sum_congr rfl (fun i _ => D.fee i)

include D in
theorem total : A.fees a B.r A.P.cells.toNat =
    ∑ i, Lane.excess A.P (C := A.C) (B.x i) :=
  D.sum univ _ (fun i => iff_of_true (mem_univ _) (D.indexEq i).2)

theorem prefixFee (i : Fin B.n) : A.fees a B.r (D.index i) = B.past i := by
  apply D.sum
  intro k
  rw [D.before,prior,mem_filter]
  exact and_iff_right (mem_univ _)

end TriAPX.Patch.Single.Assigned
