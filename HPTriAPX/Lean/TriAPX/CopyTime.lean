module
public import TriAPX.BatchTime

/-! Enumerate level, copy and local position, with dependent widths.
Counting smaller keys realizes the original ranking in both tables. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack Finset

structure CopyTime {U R : Type} (k : U → R) (x : U → Tape) {n : U → ℕ}
    (B : ∀ u, CopyIndex (n u)) : Prop where
  levels : Count k x n
  copies : Counts k x (fun u => (B u).copies)
  width : Counts k x (fun u => (B u).width)

namespace CopyTime
variable {U V R : Type} {k : U → R} {x : U → Tape} {n : U → ℕ}
  {B : ∀ u, CopyIndex (n u)} (h : CopyTime k x B)
include h

theorem pull {f : V → U} {z : V → Tape}
    (src : Fast (fun w => k (f w)) z (fun w => x (f w))) :
    CopyTime (fun w => k (f w)) z (fun w => B (f w)) :=
  ⟨Pins.count_from h.levels src,h.copies.pull src,h.width.pull src⟩

theorem size : Count k x (fun u => (B u).size) :=
  (tally h.levels (fun u i => (B u).copies i * (B u).width i)
    (fun W f z i src a => (h.copies W f z i src a).mul (h.width W f z i src a))).congr
      fun u => (B u).count.symm

theorem key (j : ∀ u, (B u).Id)
    (a : Count k x (fun u => (j u).1.val))
    (b : Count k x (fun u => (j u).2.1.val))
    (c : Count k x (fun u => (j u).2.2.val)) :
    Count k x (fun u => (B u).key (j u)) :=
  (((a.mul (h.copies.sum h.levels)).add b).mul (h.width.sum h.levels)).add c

theorem sum (r : ∀ u, (B u).Id → ℕ)
    (item : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, (B (f w)).Id),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Count (fun w => k (f w)) z (fun w => (j w).1.val) →
      Count (fun w => k (f w)) z (fun w => (j w).2.1.val) →
      Count (fun w => k (f w)) z (fun w => (j w).2.2.val) →
      Count (fun w => k (f w)) z (fun w => r (f w) (j w))) :
    Count k x (fun u => ∑ j, r u j) := by
  have e := tally h.levels (fun u i =>
    ∑ c : Fin ((B u).copies i), ∑ j : Fin ((B u).width i), r u ⟨i,c,j⟩) (by
      intro W f z i src a
      have c := h.copies W f z i src a
      have m := h.width W f z i src a
      apply tally c (fun w b => ∑ j : Fin ((B (f w)).width (i w)), r (f w) ⟨i w,b,j⟩)
      intro V g y b s d
      have i₁ := Pins.count_from a s
      have t := s.trans (src.pull g)
      apply tally (Pins.count_from m s) (fun v j => r (f (g v)) ⟨i (g v),b v,j⟩)
      intro L l q j p o
      have i₂ := Pins.count_from i₁ p
      have b₂ := Pins.count_from d p
      exact item L (f ∘ g ∘ l) q (fun w => ⟨i (g (l w)),b (l w),j w⟩)
        (p.trans (t.pull l)) i₂ b₂ o)
  exact e.congr fun _ => by rw [Fintype.sum_sigma]; simp only [Fintype.sum_prod_type]

theorem number (j : ∀ u, (B u).Id)
    (a : Count k x (fun u => (j u).1.val))
    (b : Count k x (fun u => (j u).2.1.val))
    (c : Count k x (fun u => (j u).2.2.val)) :
    Count k x (fun u => ((B u).number (j u)).val) := by
  have t := h.key j a b c
  have d := h.sum (fun u i => if (B u).key i < (B u).key (j u) then 1 else 0)
    (fun _ _ _ i src p q s => (Check.lt ((h.pull src).key i p q s)
      (Pins.count_from t src)).select (.const _ _ 1) (.const _ _ 0))
  exact d.congr fun u => (card_filter (fun i => (B u).key i < (B u).key (j u)) univ).symm

end CopyTime
end TriAPX.Program
