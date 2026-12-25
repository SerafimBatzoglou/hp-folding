module

public import FccHP.Translation

/-! Even separated by many turn runs, every through bond in a finite
PP window has the same index shift. The proof splits at internal
throughs, without a hypothesis on the ends of the window. -/
@[expose] public section
namespace FccHP.Fold.Cut
variable {w : Word} {f : Fold w} {q k M R T : ℕ} {L : Alphabet q k M}
  {x y d v p a : Site} {l u i j r s : ℤ} (c : f.Cut L R T x y d v p a l u)
include c

theorem span_eq (hi : l ≤ i ∧ i ≤ u) (hj : l ≤ j ∧ j ≤ u) (hr : l ≤ r ∧ r ≤ u)
    (hs : l ≤ s ∧ s ≤ u) (first : f.Through x y v i r) (last : f.Through x y v j s)
    (lt : i < j) : j-i = s-r := by
  revert hj hs last lt
  have walk (n : ℕ) (j s : ℤ) (width : j-i ≤ n)
      (hj : l ≤ j ∧ j ≤ u) (hs : l ≤ s ∧ s ≤ u) (last : f.Through x y v j s)
      (lt : i < j) : j-i = s-r := by
    induction n generalizing j s i r with
    | zero => omega
    | succ n ih =>
      by_cases no : ∀ b e, i < b → b < j → r < e → e < s → ¬f.Through x y v b e
      · obtain ⟨_,h,g,_⟩ := c.count hi hj hr hs first last lt no
        omega
      push Not at no
      obtain ⟨b,e,l1,u1,l2,u2,inner⟩ := no
      have hb : l ≤ b ∧ b ≤ u := by omega
      have he : l ≤ e ∧ e ≤ u := by omega
      have left := ih hi hr first b e (by omega) hb he inner l1
      have right := ih hb he inner j s (by omega) hj hs last u1
      omega
  intro hj hs last lt
  exact walk (j-i).toNat j s (by omega) hj hs last lt

theorem rigid (hi : l ≤ i ∧ i ≤ u) (hj : l ≤ j ∧ j ≤ u) (hr : l ≤ r ∧ r ≤ u)
    (hs : l ≤ s ∧ s ≤ u) (first : f.Through x y v i r) (last : f.Through x y v j s) :
    s-j = r-i := by
  rcases lt_trichotomy i j with lt|eq|lt
  · have := c.span_eq hi hj hr hs first last lt; omega
  · subst j
    have := onRow.injective c.frame.axis (PPBond.unique first last)
    omega
  · have := c.span_eq hj hi hs hr last first lt; omega

end FccHP.Fold.Cut
