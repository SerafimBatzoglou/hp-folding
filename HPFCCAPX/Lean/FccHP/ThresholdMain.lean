module

public import FccHP.ThresholdDecode

/-! Factor transfer for arbitrary nonnegative source objectives given exact Boolean threshold circuits. -/
@[expose] public section
namespace FccHP.Threshold
open Verifier Protect
variable {X : Type} {k n i j x y z V : ℕ} {R A : ℚ}

variable {a b c d u v : ℚ}

theorem monotone (m : Mode) (p : A ≤ R) (h : m.near A x y) : m.near R x y := by
  cases m <;> unfold Mode.near at * <;>
    exact h.trans (mul_le_mul_of_nonneg_right p (Nat.cast_nonneg _))

namespace Problem

variable {P : Problem X} {b : ℕ} {h : 2 ≤ b}

theorem easy (p : P.Good A P.initial) (q : A ≤ R) (Q : ℚ) : P.Transfer R Q 4 := by
  refine ⟨[.H,.P,.P,.H],fun _ => P.initial,le_refl _,?_⟩
  intro f
  exact ⟨P.ok,fun _ => ⟨P.ok,fun y ok => monotone _ q (p.2 y ok)⟩⟩

variable {lengths gates : Fin (count b (level b h R)) → ℕ}
  (D : P.Plan R lengths gates)

include D in
theorem Plan.ratio (p : 1 < R) (q : R < b) (base : P.Good b P.initial)
    (pos : ∀ i, 0 < lengths i) :
    P.Transfer R (forward b h R) (bound lengths gates (Compare.target 16) (level b h R)) := by
  obtain ⟨l,r⟩ := limits b h p q
  exact convert (D.reduce l base pos) (above b h p) r

include D in
theorem Plan.all (p : 1 < R) (base : P.Good b P.initial) (pos : ∀ i, 0 < lengths i) :
    P.Transfer R (forward b h R) (max 4 (bound lengths gates (Compare.target 16) (level b h R))) := by
  rcases le_or_gt (b:ℚ) R with e|e
  · obtain ⟨w,d,sz,g⟩ := easy base e (forward b h R)
    exact ⟨w,d,sz.trans (le_max_left _ _),g⟩
  obtain ⟨w,d,sz,g⟩ := D.ratio p e base pos
  exact ⟨w,d,sz.trans (le_max_right _ _),g⟩

/-- Deterministic maps on a supplied family of verifier circuits and their witness readings. -/
def Plan.program : Word × ((ℕ → Site) → X) :=
  if (b:ℚ) ≤ R then ([.H,.P,.P,.H],fun _ => P.initial)
  else
    let result := Verifier.compile D.C (Compare.target 16) (level b h R)
    (result.1,D.result ∘ result.2)

theorem Plan.correct (p : 1 < R) (base : P.Good b P.initial) (pos : ∀ i, 0 < lengths i) :
    let w := D.program.1
    let decode := D.program.2
    w.length ≤ max 4 (bound lengths gates (Compare.target 16) (level b h R)) ∧
    ∀ f : Fold w,
      P.valid (decode f.coord) = true ∧
        (Allowed f (forward b h R) → P.Good R (decode f.coord)) := by
  unfold program
  split
  · rename_i q
    exact ⟨le_max_left _ _,fun _ => ⟨P.ok,fun _ =>
      ⟨P.ok,fun y ok => monotone _ q (base.2 y ok)⟩⟩⟩
  rename_i q
  obtain ⟨lower,high⟩ := limits b h p (lt_of_not_ge q)
  obtain ⟨sz,dec⟩ := Verifier.verified D.C (count_pos b (level b h R)) pos le_rfl (level b h R)
  refine ⟨sz.trans (le_max_right _ _),?_⟩
  intro f
  refine ⟨(D.baseline _).1,?_⟩
  intro ok
  obtain ⟨x,y,r,z⟩ := integral f (above b h p) high ok
  exact D.transfer _ p.le (count_pos _ _) (covers b _ lower) base ((dec f).2 x y r z)

end Problem
end FccHP.Threshold
