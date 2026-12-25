module
public import TriAPX.SupplyClear

/-! Test paths in a common cell use the same high/low rule. The
vertical intervals of two different rows are disjoint in either case. -/
@[expose] public section
namespace TriAPX.Patch
open Dimensions Formula
namespace Dimensions
variable (P : Dimensions)

theorem singleCell {x j k : ℤ} (h : 4*|x-j*P.step| ≤ P.step)
    (s : 4*|x-k*P.step| ≤ P.step) : j = k := by
  have t := P.grid.2.2
  rw [abs_eq_max_neg] at h s
  rcases lt_trichotomy j k with l|e|r
  · have := mul_le_mul_of_nonneg_right (show j+1 ≤ k by omega) t.le
    rw [add_mul,one_mul] at this
    omega
  · exact e
  have := mul_le_mul_of_nonneg_right (show k+1 ≤ j by omega) t.le
  rw [add_mul,one_mul] at this
  omega

theorem stacked {i j : ℕ} (l : i < j) :
    P.height j + P.layer < P.height i ∧
    P.height j + P.lift j + 3*P.m < P.height i + P.lift i := by
  have := P.layerFit
  have := P.tiny
  have a := mul_le_mul_of_nonneg_right (show 20+(i : ℤ)+1 ≤ 20+(j : ℤ) by omega) P.sizes.1.le
  have b := mul_le_mul_of_nonneg_right
    (show 6*((P.q : ℤ)+1-j)+6 ≤ 6*((P.q : ℤ)+1-i) by omega) P.tiny.2.2.2.le
  rw [add_mul,one_mul] at a
  rw [add_mul] at b
  unfold height lift
  omega

end Dimensions
namespace Single
variable (A : Single) (a : Assignment A.v) {u v : Request A.n}

theorem cellUnique (row : (A.lane u).i = (A.lane v).i) (eq : A.cellAt a u = A.cellAt a v) :
    u = v := by
  have t : requestRow u = requestRow v := (rowsAt A.n A.book.block).unique (Nat.succ.inj row)
  rcases u with ⟨i,b|b⟩ <;> rcases v with ⟨j,c|c⟩ <;>
    simp only [requestRow,Prod.mk.injEq,reduceCtorEq,Option.some.injEq,and_false,and_true] at t
  · subst j
    have p : A.book.cell i b = A.book.cell i c := sub_left_inj.mp eq
    rcases lt_trichotomy (testPos b) (testPos c) with l|e|r
    · exact absurd p (A.book.cellOrder i l).ne
    · rw [Formula.testUnique e]
    exact absurd p.symm (A.book.cellOrder i r).ne
  rw [t.1,t.2]

theorem vertical (row : (A.lane u).i < (A.lane v).i) (eq : A.cellAt a u = A.cellAt a v) :
    A.altitude a v + A.thick a v < A.altitude a u := by
  have e : A.F.skip a u = A.F.skip a v := by
    have t := A.high_iff a u
    rw [eq,A.high_iff] at t
    simpa using t.symm
  have t := A.P.stacked row
  unfold altitude thick
  rw [e]
  split
  · simpa only [add_zero] using t.1
  exact t.2

theorem testDisjoint (ne : u ≠ v) {z : Site} (h : (A.testRun a u).visits z)
    (k : (A.testRun a v).visits z) : False := by
  obtain ⟨x,y,t,_⟩ := A.testBox a u h
  obtain ⟨s,w,r,_⟩ := A.testBox a v k
  have := A.P.grid.2.2
  have e := A.P.singleCell (x := z.1) (j := A.cellAt a u) (k := A.cellAt a v)
    (by omega) (by omega)
  rcases lt_trichotomy (A.lane u).i (A.lane v).i with l|g|f
  · exact (A.vertical a l e).not_ge (y.trans r)
  · exact ne (A.cellUnique a g e)
  exact (A.vertical a f e.symm).not_ge (w.trans t)

end Single
end TriAPX.Patch
