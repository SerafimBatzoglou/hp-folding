module

public import SquareHP.WallPlace

/-! The same placement controls the endpoints of every row along the
    two bracketing columns. No direction is imposed on the original fold. -/
@[expose] public section
namespace SquareHP.Rails.Size
open Wall

namespace Program
variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)
  {x y : B.Entry f}

noncomputable def pier (x : B.Entry f) (k : ℕ) := f.pos (B.post f x k).val

theorem pier_dist (u : x ∈ B.good f) {k : ℕ} (a : 2 ≤ k) (b : k ≤ 20) :
    Box.dist (B.pier f x k) (B.pier f x 2) ≤ 18 := by
  have t := (f.travel_rail (p := B.post f x) a
    (fun i _ v => (B.aligned f).edge x u i (by omega) (by omega))).reverse.distance
  unfold pier
  omega

theorem pick_pier (u : x ∈ B.good f) (v : y ∈ B.good f) (r : Bool)
    {k : ℕ} (a : 2 ≤ k) (b : k ≤ 20) :
    Box.dist (Wall.pick r (B.pier f x k) (B.pier f y k)) (Wall.pick r (B.pier f x 2) (B.pier f y 2)) ≤
      18 := by
  cases r
  · exact B.pier_dist f u a b
  · exact B.pier_dist f v a b

end Program

namespace Plan
variable (P : Plan)

def wallMargin := margin P.size.K P.S

theorem Scaled.wall_size {P : Plan} (H : P.Scaled) :
    2000*(P.size.wNat:ℤ) ≤ P.wallMargin ∧ 400*P.wallMargin ≤ P.S ∧
    P.size.ordinaryMass+20 ≤ P.wallMargin ∧ 4*P.size.K*P.wallMargin ≤ P.S := by
  have := H.wall_precise.sizes
  have := P.size.weight_margin
  unfold wallMargin
  exact ⟨by omega,by omega,by omega,H.wall_precise.round.2.1⟩

variable (f : Fold P.word) (low : 672*(P.size.ceiling-f.score) < P.size.mobile)
  {x y : P.program.Entry f} (U : P.program.Brackets f x y)

structure Layout (A : Chart) (r : Bool) (l : ℤ) : Prop where
  placed : Placed A (U.wall low).region P.S P.wallMargin l
    (Wall.pick r (P.program.pier f x 2) (P.program.pier f y 2))
    (Wall.pick r (P.program.pier f y 2) (P.program.pier f x 2))
  posts : ∀ k, 2 ≤ k → k ≤ 20 →
    Box.dist (A.map (Wall.pick r (P.program.pier f x k) (P.program.pier f y k))) (0,-l)
      ≤ 23*P.wallMargin ∧
    Box.dist (A.map (Wall.pick r (P.program.pier f y k) (P.program.pier f x k))) (P.S-l,0)
      ≤ 23*P.wallMargin

theorem layout (H : P.Scaled) : ∃ A r l, P.Layout f low U A r l := by
  obtain ⟨D,R,G,F⟩ := H.wall f low U
  have h := H.wall_size
  have pos := P.size.mass_pos
  have t := U.bridge_bounds low (r := 2) (d := P.S) (by decide) (fun _ => rfl)
  have mark : (P.S:ℤ) ≤ ((U.wall low).length 2:ℤ) ∧
      ((U.wall low).length 2:ℤ) ≤ P.S + P.wallMargin := by omega
  obtain ⟨_,W⟩ := (U.wall low).clock R G F h.2.1
    (show P.size.ordinaryMass + 2 ≤ P.wallMargin by omega) mark
  obtain ⟨A,r,l,J⟩ := W.place F
  have Z : Placed A (U.wall low).region P.S P.wallMargin l
      (Wall.pick r (P.program.pier f x 2) (P.program.pier f y 2))
      (Wall.pick r (P.program.pier f y 2) (P.program.pier f x 2)) := J
  refine ⟨A,r,l,Z,fun k a b => ?_⟩
  have near (i j z : Site) (n : Box.dist i j ≤ 18)
      (q : Box.dist (A.map j) z ≤ 22*P.wallMargin) :
      Box.dist (A.map i) z ≤ 23*P.wallMargin := by
    have p := Box.triangle (A.map i) (A.map j) z
    rw [A.dist] at p
    omega
  exact ⟨near _ _ _ (P.program.pick_pier f U.first U.last r a b) Z.start,
    near _ _ _ (P.program.pick_pier f U.last U.first r a b) Z.stop⟩

end Plan
end SquareHP.Rails.Size
