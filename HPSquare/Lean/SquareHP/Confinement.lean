module

public import SquareHP.Envelope

/-! Confinement of the actual boundary, with all four measured middle
    anchors in the same coordinate chart. -/
@[expose] public section
namespace SquareHP.Rails.Size
open Wall

namespace Program.Brackets
variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word}
  {x y : B.Entry f} (U : B.Brackets f x y) (low : 672*(s.ceiling-f.score) < s.mobile)

theorem trap_rim {p : Site} (m : p ∈ (U.trap low).rim) :
    p ∈ f.arc (B.post f x 6) (B.post f y 6) ∨ p ∈ f.arc (B.post f x 18) (B.post f y 18) ∨
    ∃ k, 6 ≤ k ∧ k ≤ 18 ∧ (p = B.pier f x k ∨ p = B.pier f y k) := by
  simp only [Cell.rim,trap,Aligned.cell,Fold.boundary,Fold.rail,Finset.mem_union,
    Finset.mem_image,Finset.mem_Icc] at m
  rcases m with ((u|⟨k,⟨a,b⟩,e⟩)|v)|⟨k,⟨a,b⟩,e⟩
  · exact .inl u
  · exact .inr (.inr ⟨k,a,b,.inr e.symm⟩)
  · right; left
    unfold Fold.arc at v ⊢
    rwa [min_comm,max_comm]
  · exact .inr (.inr ⟨k,a,b,.inl e.symm⟩)

end Program.Brackets

namespace Plan
variable (P : Plan) (f : Fold P.word) (low : 672*(P.size.ceiling-f.score) < P.size.mobile)
  {x y : P.program.Entry f} (U : P.program.Brackets f x y)
  (A : Chart) (r : Bool) (l : ℤ)

structure Confinement : Prop where
  scale : Wall.Scale P.S P.Z P.wallMargin l
  shift : l ≤ 500*(P.Z:ℤ)+54*P.wallMargin
  lower : ∀ j, Middle j → supDist (A.map (P.origin f 4 (Wall.index r j)))
    (atStation P.S P.Z j-l,25*(P.Z:ℤ)) ≤ 100*P.wallMargin
  upper : ∀ j, Middle j → supDist (A.map (P.origin f 16 (Wall.index r j)))
    (atStation P.S P.Z j-l,125*(P.Z:ℤ)) ≤ 100*P.wallMargin
  rim : ∀ p ∈ (U.trap low).rim, Envelope P.S P.Z P.wallMargin l (A.map p)

variable {P f low U A r l}

theorem Layout.confine (L : P.Layout f low U A r l) (S : P.Scaled) (T : P.FrameBound) :
    P.Confinement f low U A r l := by
  obtain ⟨M,t,v,R,V,Q⟩ := L.anchored S T (k := 4) (.inl rfl) (by decide)
  obtain ⟨N,u,w,B,W,D⟩ := L.anchored S T (k := 16) (.inr (.inr rfl)) (by decide)
  have K := L.scale S T
  have g := K.limit R
  have a := K.lower_high R
  have b := K.upper_high R B (by
    intro i h
    rw [V i h.lt,W i h.lt]
    exact P.across_rails f low A S (index_lt r h.lt))
  refine ⟨K,g,?_,?_,?_⟩
  · intro j h
    rw [← V j h.lt]
    exact a.station K h
  · intro j h
    rw [← W j h.lt]
    exact b.station K h
  intro p hp
  rcases U.trap_rim low hp with m|m|⟨k,e,h,q⟩
  · obtain ⟨i,j,c,z⟩ := Q p m
    rw [← z]
    exact a.envelope K g j c
  · obtain ⟨i,j,c,z⟩ := D p m
    rw [← z]
    exact b.envelope K g j c
  · exact Envelope.post K g A r (L.posts k (by omega) (by omega)) q

end Plan
end SquareHP.Rails.Size
