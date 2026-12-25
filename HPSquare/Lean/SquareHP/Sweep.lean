module

public import SquareHP.ColumnCrossing

/-! Sweep any interval whose endpoints do not cut through an earlier
    dip. Choose the leftmost remaining column by physical coordinate.
    Neither the assignment nor the order in the word needs sorting. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} (P : A.Assignment) {t : ℕ} {x z : ℤ}

def cutOK (t : ℕ) (x : ℤ) := ∀ i ∈ A.objects, t < A.s.visitAt i →
  P.colR i ≤ x ∨ x ≤ P.colL i

def dips (t : ℕ) (x z : ℤ) :=
  A.objects.filter (fun i => t < A.s.visitAt i ∧ x ≤ P.colL i ∧ P.colR i ≤ z)

def sweepLength (t : ℕ) (x z : ℤ) := (z-x).toNat+2*∑ i ∈ P.dips t x z, P.dropBy i

theorem sweep_aux (h : A.s.isPass t) (S : Finset ℕ) (ord : x ≤ z)
    (inside : ∀ i ∈ S, i ∈ A.objects ∧ t < A.s.visitAt i ∧ x ≤ P.colL i ∧ P.colR i ≤ z)
    (outside : ∀ i ∈ A.objects, t < A.s.visitAt i → i ∉ S → P.colR i ≤ x ∨ z ≤ P.colL i) :
    Across x z (A.s.passY t) ((z-x).toNat+2*∑ i ∈ S, P.dropBy i) (P.PassRegion t) := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|pos
    · subst S
      simp only [Finset.sum_empty,mul_zero,add_zero]
      exact P.through_gap h ord (fun i m u => outside i m u (by simp))
    obtain ⟨i,mem,leftmost⟩ := S.exists_min_image P.colL pos
    obtain ⟨m,early,lo,hi⟩ := inside i mem
    have w := P.col_order m
    have prefixRun := P.through_gap h lo (by
      intro j n u
      by_cases b : j ∈ S
      · exact .inr (leftmost j b)
      have := outside j n u b
      omega)
    have rest := ih _ (Finset.erase_ssubset mem) hi (by
      intro j g
      obtain ⟨ne,b⟩ := Finset.mem_erase.mp g
      obtain ⟨n,u,_,v⟩ := inside j b
      have := leftmost j b
      have := P.col_order n
      have g := P.column_gap n m ne
      have a : 0 < A.s.unitZ := A.fixed.scale.pos
      refine ⟨n,u,?_,v⟩
      unfold colL colR at *
      omega) (by
      intro j n u missing
      by_cases e : j = i
      · exact .inl (by rw [e])
      have := outside j n u (fun b => missing (Finset.mem_erase.mpr ⟨e,b⟩))
      omega)
    have r := (prefixRun.join (P.through_dip m h early)).join rest
    rw [← Finset.add_sum_erase S P.dropBy mem]
    rw [show (z-x).toNat + 2*(P.dropBy i+∑ j ∈ S.erase i, P.dropBy j) =
      (P.colL i-x).toNat + ((P.colR i-P.colL i).toNat + 2*P.dropBy i) +
      ((z-P.colR i).toNat+2*∑ j ∈ S.erase i, P.dropBy j) by omega]
    exact r

theorem sweep (h : A.s.isPass t) (ord : x ≤ z) (l : P.cutOK t x) (r : P.cutOK t z) :
    Across x z (A.s.passY t) (P.sweepLength t x z) (P.PassRegion t) := by
  apply P.sweep_aux h _ ord
  · exact fun _ g => Finset.mem_filter.mp g
  intro i m u missing
  have := l i m u
  have := r i m u
  by_contra! no
  exact missing (Finset.mem_filter.mpr ⟨m,u,by omega,by omega⟩)

end SquareHP.Rails.Instance.Assignment
