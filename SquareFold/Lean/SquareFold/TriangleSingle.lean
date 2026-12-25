module

public import SquareFold.WideArcPhysical
public import SquareFold.TrianglePeak

/-! With 22 doubles and no singleton a bin of 13 sites represents
seven midpoints, impossible with at least 39 centers. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP SquareFold.Units Large
open Sites (Board)
variable {w : Word} {b : Board w} {U V P : Finset ℤ} {t a : ℤ}
    {A B D : Finset (Idx w)} {rev : Bool}

theorem Frame.six_reps (p : Frame b U V t) (z : Limited b 15) (h : Cluster U V P a)
    (n : V.card = 22) (big : 39 ≤ U.card) : P.card ≤ 6 := by
  have i := p.tokens _ (h.sub h.first)
  have r := p.rot i.1 i.2
  have k := h.rolled (t := a) p (fun x m => by have := h.lo x m; omega)
  rw [show roll b.n a a = a by simp [roll]] at k
  have vn : (turn b V a).card = 22 := (p.right.roll_card b.pos (Finset.Subset.refl _) _).trans n
  obtain ⟨v,g⟩ := r.index (k.sub k.first) vn
  have win := g.windows z (by decide)
  have eq : (turn b P a).card = P.card := p.right.roll_card b.pos h.sub _
  have total : (turn b U a).card = U.card := p.left.roll_card b.pos (Finset.Subset.refl _) _
  by_contra! bad
  have zero := g.rank 0 (by decide)
  rw [g.start] at zero
  have e := (g.run (i := 6) k (by omega)).2
  rw [zero,zero_add] at e
  exact win.seven (by rw [g.zero,g.total,total]; omega) e

theorem triangle_single (s : Alignment.Sides A B) (d : Disjoint A B)
    (l : A ⊆ D) (r : B ⊆ D) (z : Limited (Sites.board rev D) 15)
    (n : (mids rev B).card = 22) (no : units B = 22) (big : 39 ≤ units A) :
    Parts (lengthsY rev A B) 12 := by
  apply bins_parts
  intro u i
  let b := Sites.board rev D
  let U := X rev (centers A)
  let V := mids rev B
  let S := X rev (partY rev A B u)
  have p : Frame b U V (start w rev) := physical s d l r rev
  have gap : Arc.Gap (X rev A) S u := Arc.actual_gap d i
  have ns : S.card = outY rev A B u := X_card _ _
  have nx : U.card = units A := by unfold U; rw [X_card,center_card]
  have ny : V.card = 22 := n
  have e : ∀ x ∈ V, x-1 ∈ X rev B ∧ x+1 ∈ X rev B :=
    fun _ a => ⟨(mid_endpoints a).1,(mid_endpoints a).2.1⟩
  have f := reps_card p.right e (show S ⊆ X rev B from Finset.image_mono _ partY_sub)
  have := mid_count rev B
  have eq : (X rev B).card = B.card := X_card _ _
  have ni : (turn b (reps V S) u).card = (reps V S).card :=
    p.right.roll_card b.pos reps_sub _
  have us : U ⊆ X rev A := Finset.image_mono _ (center_sub A)
  obtain ⟨_,left,_⟩ := s
  by_contra! hi
  obtain ⟨a,ha⟩ := p.cluster gap (evenSpace_X left rev) us i (Finset.card_pos.mp (by omega))
  have a0 := inside (head_mem gap.head)
  have fr := p.rot a0.1.le a0.2
  have x : (turn b U u).card = U.card := p.left.roll_card b.pos (Finset.Subset.refl _) _
  have y : (turn b V u).card = V.card := p.right.roll_card b.pos (Finset.Subset.refl _) _
  have := fr.six_reps z ha (by omega) (by omega)
  omega

end SquareFold.Swing.Arcs
