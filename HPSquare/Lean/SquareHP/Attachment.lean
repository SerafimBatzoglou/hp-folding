module

public import SquareHP.Origin

/-! A single origin for the four differently placed activation regions.
    The time bound includes every P of each central attachment subwalk. -/
@[expose] public section
namespace SquareHP

def Box.Near (D : Box) (o : Site) (d : ℤ) :=
  D.x0 ≤ o.1+d ∧ o.1-d ≤ D.x1 ∧ D.y0 ≤ o.2+d ∧ o.2-d ≤ D.y1

theorem Box.near_of_has {D : Box} {o x : Site} {d : ℤ} (has : D.Has x) (b : Box.dist o x ≤ d) :
    D.Near o d := by
  unfold Box.Has at has
  unfold Box.dist at b
  unfold Near
  omega

theorem Fold.early {w : Word} (f : Fold w) {x y : HPos w} {a t : ℕ} {d : ℤ}
    (p : betweenTimes x y t)
    (u : a ≤ x.val.val ∧ (x.val.val : ℤ) ≤ a+d)
    (v : a ≤ y.val.val ∧ (y.val.val : ℤ) ≤ a+d) :
    a ≤ t ∧ (t : ℤ) ≤ a+d ∧ Box.dist (f.atTime a) (f.atTime t) ≤ d := by
  unfold betweenTimes at p
  have le : a ≤ t := by omega
  have b := f.time_distance le (by omega : t < w.length)
  exact ⟨le,by omega,by omega⟩

theorem between_first {w : Word} (x y : HPos w) : betweenTimes x y x.val.val :=
  ⟨min_le_left _ _,le_max_left _ _⟩

theorem Fold.near_at {w : Word} (f : Fold w) {D : Box} {o : Site} {d : ℤ} (i : Idx w)
    (m : D.Has (f.pos i)) (p : Box.dist o (f.atTime i.val) ≤ d) : D.Near o d := by
  rw [f.at_index] at p
  exact Box.near_of_has m p

namespace Rails.Size.Program
variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)
  (low : 672*(s.ceiling-f.score) < s.mobile) {l : ℕ} (h : Block l)

theorem track_line (k : ℕ) :
    B.lineNo (B.trackAt f low h k (l+2)) = l+2 :=
  (B.local_aligned f l).row _ ((B.numbered f low h).valid k) _ (by omega) (by omega)

theorem along_rim {i b : ℕ} (ok : i+1 < (B.centers f l).card) (off : b ≤ 2) :
    f.pos (B.trackAt f low h i (l+2)).val ∈ (B.localCell f low h ok off).rim := by
  apply Finset.mem_union_right
  exact Finset.mem_image_of_mem (fun r => f.pos (B.trackAt f low h i r).val)
    (show l+2 ∈ Finset.Icc (l+b) (l+b+2) from Finset.mem_Icc.mpr ⟨by omega,by omega⟩)

end Rails.Size.Program

namespace Rails.Size.Plan.Trigger
variable {P : Plan} {f : Fold P.word} {low : 672*(P.size.ceiling-f.score) < P.size.mobile}
  {l j i a : ℕ} {h : Program.Block l} {r : Fin 5} (T : P.Trigger f low h j i a r)
include T

theorem attachment {t : ℕ}
    (p : betweenTimes (P.program.trackAt f low h i (l+2))
      (P.program.trackAt f low h (i+1) (l+2)) t) :
    P.originTime l j ≤ t ∧ (t : ℤ) ≤ P.originTime l j + P.size.ordinaryMass ∧
    Box.dist (P.origin f l j) (f.atTime t) ≤ P.size.ordinaryMass := by
  obtain ⟨x,y⟩ := T.middle 2
  have lt := (P.program.grid f low h 2).strict i (i+1) (by omega) T.held.1
  have left := P.short_run h T.valid (P.program.track_line f low h i) x (lt.le.trans y)
  have right := P.short_run h T.valid (P.program.track_line f low h (i+1)) (x.trans lt.le) y
  exact f.early p left right

theorem near_origin {b : ℕ} {off : b ≤ 2} {D : Box} {m : ℕ} {z e : ℤ}
    (R : (P.program.localCell f low h T.held.1 off).Room D m z e) :
    D.Near (P.origin f l j) P.size.ordinaryMass := by
  have m := P.program.along_rim f low h T.held.1 off
  have a := R.incl _ m
  exact f.near_at (P.program.trackAt f low h i (l+2)).val a
    (T.attachment (between_first _ _)).2.2

theorem placed (scale : P.Scaled) {b : ℕ} (off : b ≤ 2)
    (choice : (b = 0 ∧ r = 1) ∨ (b = 2 ∧ r = 3)) :
    let C := P.program.localCell f low h T.held.1 off
    ∃ D, C.Room D (l+r.val) (P.z l j) P.allowance ∧
      Scan.Budget C.value C.contour D (P.cut l j) ∧
      D.Filled C.region (P.z l j) (P.cut l j) ∧
      D.Near (P.origin f l j) (P.cut l j) := by
  obtain ⟨D,R,B,S⟩ := T.filled scale off choice
  refine ⟨D,R,B,S,?_⟩
  have q := T.near_origin R
  have := scale.active_bounds h T.valid
  unfold Box.Near at *
  omega

end Rails.Size.Plan.Trigger
end SquareHP
