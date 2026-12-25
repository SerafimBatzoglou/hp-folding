module

public import HP3D.Stack

/-! The large-H branch. Isolate precisely the single signed loss estimate
still needed from the HALO geometry. -/
@[expose] public section
namespace HP3D
open FccHP Letter

/-- Signed k=11 inequality, without the optional constant loss or other k. -/
def Halo : Prop := ∀ (a : Gaps) (f : Fold (core a)),
  57 * longs a ≤ 1469 * f.deficit + 69 * groups a + 12 * positives a

theorem signed_bound (halo : Halo) (l : ℕ) (a : Gaps) (r : ℕ)
    (f : Fold (tails l (core a) r)) : 5876 * (f.score:ℤ) ≤ price (a ++ [0]) := by
  rw [price_zero]
  have e := charged_tails l a r f
  have h := halo a ((strip l (core a) r).cut f)
  omega

def padded (m : ℕ) (best : Gaps → Path) (l : ℕ) (a : Gaps) (r : ℕ) :=
  List.replicate l up ++ (largePath m best (a ++ [0]) ++ List.replicate r up)

theorem placed_tail (n : ℕ) : Placed (List.replicate n P) (List.replicate n up) :=
  ⟨by simp,vertical _⟩

variable {k m : ℕ} {best : Gaps → Path}

/-- Purely physical predicate, independent of timing or the test used by the solver. -/
def Achieves (w : Word) (p : Path) :=
  p.length = w.length ∧ Route p ∧ ∀ f : Fold w, 3 * f.score ≤ 4 * hits w p

theorem large_achieves (halo : Halo) (fixed : FixedBlock k m) (sel : Selects k m best)
    (l : ℕ) (a : Gaps) (r : ℕ) (big : threshold m ≤ a.length + 1) :
    Achieves (tails l (core a) r) (padded m best l a r) := by
  obtain ⟨ok,t⟩ := large_valid fixed sel (a ++ [0]) (by simpa using big)
  rw [profit,body_zero] at t
  rw [body_zero] at ok
  have right := ok.append (placed_tail r)
  have whole := (placed_tail l).append right
  refine ⟨whole.span,whole.bridge.toRoute,fun f => ?_⟩
  have a₁ := ok.add (placed_tail r)
  have a₂ := (placed_tail l).add right
  have ub := signed_bound halo l a r f
  unfold padded
  unfold tails at ub ⊢
  omega

/-- Shape is parsed here only for the large branch. Smaller inputs are handled
by another search. The all-P case also goes to that search. -/
def paddedWord (m : ℕ) (best : Gaps → Path) (w : Word) :=
  match Shape.parse w with
  | .polar n => List.replicate n up
  | .chain l a r => padded m best l a r

theorem padded_achieves (halo : Halo) (fixed : FixedBlock k m) (sel : Selects k m best)
    (w : Word) (big : threshold m ≤ (hs w).card) :
    Achieves w (paddedWord m best w) := by
  suffices aux : ∀ d : Shape, threshold m ≤ (hs d.word).card →
      Achieves d.word (paddedWord m best d.word) by
    have t := aux (Shape.parse w)
    rw [Shape.word_parse] at t
    exact t big
  intro d h
  rw [Shape.h_word] at h
  rw [paddedWord,Shape.parse_word]
  cases d with
  | polar n =>
    have p : 0 < threshold m := Nat.mul_pos (by omega) fixed.1
    exact False.elim (Nat.not_lt_of_ge h p)
  | chain l a r => exact large_achieves halo fixed sel l a r h

end HP3D
