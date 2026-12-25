module

public import SquareHP.SectionBounds

/-! Bound the full nominal box of a mobile origin by testing two
    opposite, guaranteed face indices. The origin need not be filled. -/
@[expose] public section
namespace SquareHP
open Quadrant Wall

structure Wall.MobileBounds (S Z d l z : ℤ) (p : Site) : Prop where
  rough : -1200*Z ≤ p.1+l ∧ p.1+l ≤ S+1200*Z ∧ -1700*Z ≤ p.2 ∧ p.2 ≤ 1200*Z
  fits : 2050*Z ≤ p.1+l → p.1+l ≤ S-2050*Z →
    25*Z-156*d ≤ p.2-z ∧ p.2+z ≤ 125*Z+50*d

theorem Quadrant.Four.bounds {T : Set Site} {o : Site} {S Z d l z c : ℤ}
    (F : Four T o z c) (A : Chart) (pos : 0 < c) (wide : 400*c ≤ z)
    (le : c ≤ d) (size : z ≤ 44*Z) (all : ∀ x ∈ T, Envelope S Z d l (A.map x)) :
    MobileBounds S Z d l z (A.map o) := by
  let a := z-10*c
  let p := A.map o
  have h (x : Site) (u : minDist p x = a) (v : supDist p x = a) :
      Envelope S Z d l x := by
    have n : A.back x ∈ T := by
      apply F.annulus
      · rw [← A.min_dist,A.map_back]
        exact le_trans (show 4*c ≤ a by unfold a; omega) u.ge
      · rw [← A.sup,A.map_back]
        exact v.le
    simpa only [A.map_back] using all _ n
  have m : 0 ≤ a := by unfold a; omega
  have q := h (p.1-a,p.2-a) (by simp only [minDist]; omega) (by simp only [supDist]; omega)
  have r := h (p.1+a,p.2+a) (by simp only [minDist]; omega) (by simp only [supDist]; omega)
  change MobileBounds S Z d l z p
  constructor
  · have u := q.rough
    have v := r.rough
    simp only at u v
    omega
  intro b e
  have n : a ≤ 44*Z := by unfold a; omega
  have u := (q.central (by simp only; omega) (by simp only; omega)).1
  have v := (r.central (by simp only; omega) (by simp only; omega)).2
  simp only [a] at u v
  omega

namespace Rails.Size.Plan
variable {P : Plan} {f : Fold P.word} {low : 672*(P.size.ceiling-f.score) < P.size.mobile}
  {x y : P.program.Entry f} {U : P.program.Brackets f x y}
  {A : Chart} {r : Bool} {l : ℤ} {h : Program.Block 10} {j : ℕ}

theorem Confinement.mobile (C : P.Confinement f low U A r l)
    (S : P.Scaled) (G : P.Cluster f low h j) :
    MobileBounds P.S P.Z P.wallMargin l (P.z 10 j) (A.map (P.origin f 10 j)) := by
  obtain ⟨p,_,w⟩ := S.active_bounds h G.valid
  have sz := (S.mobile j G.valid).2
  apply (G.four S).bounds A p w (P.cut_le_wall S h G.valid)
  · change ((2*P.radii j : ℕ):ℤ) ≤ 44*(P.Z:ℤ)
    omega
  exact fun _ m => C.inside (G.strip U rfl m)

end Rails.Size.Plan
end SquareHP
