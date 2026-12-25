module

public import SquareHP.Enclose

/-! The geometric hypotheses of the enclosure calculation follow from
    alignment on any row interval in an actual low-loss fold. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
variable {s : Size} (B : s.Program)

/-- Intersecting backbone intervals on single arms belong to the same row. -/
theorem common_row {u v x y : HPos B.schedule.tape.word} {t : ℕ}
    (a : B.lineNo u = B.lineNo v) (b : B.lineNo x = B.lineNo y)
    (h : betweenTimes u v t) (g : betweenTimes x y t) : B.lineNo u = B.lineNo x := by
  have d := B.line_eq.mp a
  have e := B.line_eq.mp b
  unfold betweenTimes at h g
  rcases lt_trichotomy (B.arm u).val (B.arm x).val with l|m|r
  · have p := B.arm_lt l
    have q := B.arm_lt (i := v) (k := x) (by rwa [← d])
    have z := B.arm_lt (i := u) (k := y) (by rwa [← e])
    have w := B.arm_lt (i := v) (k := y) (by rwa [← e,← d])
    omega
  · exact B.line_eq.mpr (Fin.ext m)
  · have p := B.arm_lt r
    have q := B.arm_lt (i := x) (k := v) (by rwa [← d])
    have z := B.arm_lt (i := y) (k := u) (by rwa [← e])
    have w := B.arm_lt (i := y) (k := v) (by rwa [← e,← d])
    omega

namespace Aligned
variable {B} {f : Fold B.schedule.tape.word} {ι : Type} {I : Finset ι}
  {v : ι → ℕ → HPos B.schedule.tape.word} {lo hi l m h : ℕ}
  (A : B.Aligned f I v lo hi) {i j : ι}
include A

theorem separate (u : i ∈ I) (w : j ∈ I) (bot : lo ≤ l) (top : h ≤ hi) :
    Separate (v i) (v j) l h := by
  intro x lx xh y ly yh t ex ey
  have a := A.row i u x (by omega) (by omega)
  have b := A.row j w x (by omega) (by omega)
  have c := A.row i u y (by omega) (by omega)
  have d := A.row j w y (by omega) (by omega)
  exact c.symm.trans ((B.common_row (c.trans d.symm) (a.trans b.symm) ey ex).trans a)

theorem paired (low : 672*(s.ceiling-f.score) < s.mobile)
    (u : i ∈ I) (w : j ∈ I) (bot : lo ≤ l) (top : h ≤ hi) :
    f.Paired (v i) (v j) l h := by
  have p : f.linked (v i) l h := fun r a b => A.edge _ u r (by omega) (by omega)
  have q : f.linked (v j) l h := fun r a b => A.edge _ w r (by omega) (by omega)
  refine ⟨p,q,?_,?_⟩
  · intro r a b
    exact B.same_contacts f (p r a b) (q r a b)
      ((A.row i u r (by omega) (by omega)).trans (A.row j w r (by omega) (by omega)).symm)
      ((A.row i u (r+1) (by omega) (by omega)).trans (A.row j w (r+1) (by omega) (by omega)).symm)
  · intro r a b
    refine B.turns f low (p r a (by omega)) (p (r+1) (by omega) b) ?_ rfl ?_
    · rw [A.row i u r (by omega) (by omega),A.row i u (r+1) (by omega) (by omega)]
    · rw [A.row i u (r+1) (by omega) (by omega),A.row i u (r+1+1) (by omega) (by omega)]

theorem enclose (low : 672*(s.ceiling-f.score) < s.mobile)
    (u : i ∈ I) (w : j ∈ I) (bot : lo ≤ l) (top : h ≤ hi) (le : l ≤ h) :
    ∃ D : Box, (∀ x ∈ f.boundary (v i) (v j) l h, D.Has x) ∧
      D.border ≤ (spacing (v i l) (v j l) : ℤ) + spacing (v i h) (v j h) + 2*(↑(h-l) : ℤ) ∧
      (∀ r, l < r → r < h → f.openArc (v i r) (v j r) ⊆ D.core) :=
  (A.paired low u w bot top).enclosure B.tailed (A.separate u w bot top) le

theorem perimeter (low : 672*(s.ceiling-f.score) < s.mobile)
    (u : i ∈ I) (w : j ∈ I) (bot : lo ≤ l) (top : h ≤ hi) (lm : l < m) (mh : m < h)
    {V : ℤ} (side : 3 ≤ V) (load : V^2 - V ≤ (spacing (v i m) (v j m) : ℤ)) :
    4*V < (spacing (v i l) (v j l) : ℤ) + spacing (v i h) (v j h) + 2*(↑(h-l) : ℤ) :=
  (A.paired low u w bot top).perimeter B.tailed (A.separate u w bot top) lm mh side load

end Aligned
end SquareHP.Rails.Size.Program
