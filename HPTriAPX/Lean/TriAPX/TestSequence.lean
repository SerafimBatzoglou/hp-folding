module
public import TriAPX.RowTiming

/-! Verify that the concrete 49 test centers in a clause move
strictly to the right in testPos order, in any level block. -/
@[expose] public section
namespace TriAPX.Formula
variable {v n : ℕ} (F : Formula v n)

theorem roots (s : F.Sorted) (i : Fin n) :
    StrictMono (fun j => (F.rootVar i j).val) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro b
  fin_cases b
  · exact (s i).1
  exact (s i).2

theorem centerOrder (s : F.Sorted) (i : Fin n) {u t : Test} (lt : testPos u < testPos t) :
    F.key (F.center i u) < F.key (F.center i t) := by
  rcases u with a|⟨b,j⟩ <;> rcases t with c|⟨d,k⟩ <;> simp only [testPos] at lt
  · exact F.blocks (x := F.center i (.inl a)) (y := F.center i (.inl c))
      (F.roots s i (show a < c by omega))
  · rcases lt_or_ge a d.castSucc with l|l
    · apply F.blocks
      exact F.roots s i l
    have e : a = d.castSucc := Fin.ext (by simp only [Fin.le_def,Fin.val_castSucc] at l ⊢; omega)
    rw [e]
    exact F.advance_after i d k
  · apply F.blocks
    exact F.roots s i (show b.castSucc < c by simp only [Fin.lt_def,Fin.val_castSucc]; omega)
  rcases lt_or_ge b d with l|l
  · apply F.blocks
    exact F.roots s i (Fin.castSucc_lt_castSucc_iff.mpr l)
  have e : b = d := Fin.ext (by omega)
  subst d
  exact F.advance_order i b (by omega)

theorem inverseOrder (f : Bool) (a b : Fin 49) (h : if f then a < b else b < a) :
    testPos ((testNumber f).symm a) < testPos ((testNumber f).symm b) := by
  have v (k : Fin 49) : (if f then testPos ((testNumber f).symm k)
      else 48-testPos ((testNumber f).symm k)) = k.val :=
    congrArg Fin.val ((testNumber f).apply_symm_apply k)
  have := v a
  have := v b
  have := testBound ((testNumber f).symm a)
  have := testBound ((testNumber f).symm b)
  split_ifs at * <;> omega

end TriAPX.Formula

namespace TriAPX.Patch.Dimensions.Listing
open Formula
variable {v n : ℕ} {P : Dimensions} {F : Formula v n} {C : P.D.Catalog} (B : P.Listing F C)

theorem cellOrder (i : Fin n) {u t : Test} (lt : testPos u < testPos t) :
    B.cell i u < B.cell i t := by
  have q : B.center i u < B.center i t := B.ordered (F.centerOrder B.sorted i lt) 1 1
  have := testOrder q (F.shiftRange i u) (F.shiftRange i t) 0
  unfold cell
  omega

def longRow (i : Fin n) : P.Program C where
  r := B.main i
  n := 49
  x := B.tests i
  j k := B.cell i ((B.atTest i).symm k)
  valid k := by
    have := testRange (B.center i ((B.atTest i).symm k))
      (F.shiftRange i ((B.atTest i).symm k)) (p := 0) (by decide)
    simp only [mul_zero,sub_zero] at this
    exact this
  order k l h := B.cellOrder i (inverseOrder (B.main i).forward k l h)

def shortRow (i : Fin n) (t : Advance) : P.Program C where
  r := B.brief i t
  n := 1
  x := B.checks i t
  j _ := B.shortCell i t
  valid _ := by
    have := testRange (B.center i (.inr t)) (d := -1) (by decide) (p := 0) (by decide)
    simp only [mul_zero,sub_zero] at this
    exact this
  order _ _ h := by split at h <;> omega

end TriAPX.Patch.Dimensions.Listing
