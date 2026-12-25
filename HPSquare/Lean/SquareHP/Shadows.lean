module

public import SquareHP.Packing

/-! Integer abscissas in half-open projections. The bad columns of a
    piece cost at most 2e per square, regardless of order or tangencies. -/
@[expose] public section
namespace SquareHP.Strip

def fringe (x r e : ℤ) := Finset.Ico (x-r) (x-r+e) ∪ Finset.Ico (x+r-e) (x+r)

def fringes (n : ℕ) (rad : ℕ → ℤ) (pos : ℕ → Site) (e : ℤ) :=
  (Finset.range n).biUnion (fun j => fringe (pos j).1 (rad j) e)

theorem fringe_card (x r : ℤ) {e : ℤ} (h : 0 ≤ e) : ((fringe x r e).card : ℤ) ≤ 2*e := by
  have a := Finset.card_union_le (Finset.Ico (x-r) (x-r+e)) (Finset.Ico (x+r-e) (x+r))
  rw [Int.card_Ico,Int.card_Ico] at a
  unfold fringe
  omega

theorem fringes_card {n : ℕ} (rad : ℕ → ℤ) (pos : ℕ → Site) {e : ℤ}
    (h : 0 ≤ e) (size : n ≤ 30) : ((fringes n rad pos e).card : ℤ) ≤ 60*e := by
  have a : (fringes n rad pos e).card ≤ ∑ _j ∈ Finset.range n, (2*e).toNat := by
    apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro j _
    have := fringe_card (pos j).1 (rad j) h
    omega
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at a
  have := a.trans (Nat.mul_le_mul_right _ size)
  omega

structure Section where
  lo : ℤ
  hi : ℤ
  y : ℤ
  radius : ℤ

namespace Section

def Covered (S : Section) (n : ℕ) (rad : ℕ → ℤ) (pos : ℕ → Site) : Prop :=
  n ≤ 30 ∧ ∀ x : ℤ, S.lo ≤ x → x < S.hi →
    ∃ j, j < n ∧ (pos j).2 = S.y ∧ S.radius ≤ rad j ∧
      (pos j).1-rad j ≤ x ∧ x < (pos j).1+rad j

def Overlap (S T : Section) (a : ℤ) := max S.lo T.lo + a ≤ min S.hi T.hi

def Deep (x : ℤ) (p : Site) (r e : ℤ) := p.1-r+e ≤ x ∧ x < p.1+r-e

theorem Covered.deep {S : Section} {n : ℕ} {rad : ℕ → ℤ} {pos : ℕ → Site}
    (C : S.Covered n rad pos) {x e : ℤ} (l : S.lo ≤ x) (h : x < S.hi)
    (a : x ∉ fringes n rad pos e) :
    ∃ j, j < n ∧ (pos j).2 = S.y ∧ S.radius ≤ rad j ∧ Deep x (pos j) (rad j) e := by
  obtain ⟨j,u,y,r,p,q⟩ := C.2 x l h
  have b : x ∉ fringe (pos j).1 (rad j) e :=
    fun m => a (Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr u,m⟩)
  simp only [fringe,Finset.mem_union,Finset.mem_Ico] at b
  exact ⟨j,u,y,r,by unfold Deep; omega⟩

theorem clean_column {S T : Section} {a : ℤ} {U V : Finset ℤ}
    (o : S.Overlap T a) (small : (U.card:ℤ)+V.card < a) :
    ∃ x, S.lo ≤ x ∧ x < S.hi ∧ T.lo ≤ x ∧ x < T.hi ∧ x ∉ U ∧ x ∉ V := by
  by_contra! bad
  have sub : Finset.Ico (max S.lo T.lo) (min S.hi T.hi) ⊆ U ∪ V := by
    intro x hx
    have := Finset.mem_Ico.mp hx
    apply Finset.mem_union.mpr
    exact or_iff_not_imp_left.mpr (bad x (by omega) (by omega) (by omega) (by omega))
  have c := (Finset.card_le_card sub).trans (Finset.card_union_le U V)
  rw [Int.card_Ico] at c
  unfold Overlap at o
  omega

end Section
end SquareHP.Strip
