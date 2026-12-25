module

public import SquareHP.RailRoute

/-! Produce the geometric rail from one of the actual central boundary
    subwalks. Every vertex is covered, including all P sites. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
open Wall

variable {P : Plan} {f : Fold P.word} {low : 672*(P.size.ceiling-f.score) < P.size.mobile}
  {x y : P.program.Entry f} {U : P.program.Brackets f x y}
  {A : Chart} {r : Bool} {l : ℤ} {k : ℕ}

noncomputable def runSites (P : Plan) (f : Fold P.word) (x y : P.program.Entry f) (k : ℕ) :=
  f.arc (P.program.post f x (k+2)) (P.program.post f y (k+2))

theorem Layout.rail (L : P.Layout f low U A r l) (S : P.Scaled) (h : Program.Block k) (n : k ≠ 10) :
    ∃ N t v, Rail P.S P.Z P.wallMargin l (P.liftZ k) N t v ∧
      (∀ j, j < 4 → v (t j) = A.map (P.origin f k (Wall.index r j))) ∧
      ∀ p ∈ P.runSites f x y k, ∃ i, 0 ≤ i ∧ i ≤ N ∧ v i = A.map p := by
  let a := (P.program.post f x (k+2)).val
  let b := (P.program.post f y (k+2)).val
  have C : P.RailClock k a.val b.val := P.bracket_clock f U h n
  have e := C.bounds S (show 0 < 4 by decide)
  have le : a.val ≤ b.val := e.1.le.trans e.2.le
  have z := h.range
  have post := L.posts (k+2) (by omega) (by omega)
  refine ⟨(b.val:ℤ)-a.val,P.stopAt k a.val b.val r,route f A r a.val b.val,
    ⟨?_,?_,C.total S,fun _ _ => route_speed f A r C.len,
      fun _ p => C.stop_valid S r p,fun _ p => C.stop_time S r p⟩,
    fun _ p => C.stop_position S r f A p,fun _ p => route_arc f A r
      (x := P.program.post f x (k+2)) (y := P.program.post f y (k+2)) le p⟩
  · rw [route_start,f.at_index a,f.at_index b]
    exact post.1
  · rw [route_end,f.at_index a,f.at_index b]
    exact post.2

end SquareHP.Rails.Size.Plan
