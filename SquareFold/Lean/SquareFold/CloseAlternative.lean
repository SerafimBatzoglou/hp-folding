module

public import SquareFold.CloseJoint
public import SquareFold.CloseBunch
public import SquareFold.CloseSingle

/-! A five-center group excludes five representatives in every
opposite bin, even though the two bins are measured at different cuts. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP SquareFold.Units Large Near
open Sites (Board)
variable {w : Word} {b : Board w} {U V P R : Finset ℤ} {t a : ℤ}
    {A B D : Finset (Idx w)} {rev : Bool}

theorem Frame.joint (p : Frame b U V t) (z : Low b 12) (h : Cluster U V P a)
    (size : V.card = 16) (big : 32 ≤ U.card) (r : Bunch b U V R t)
    (large : 5 ≤ R.card) : P.card ≤ 4 := by
  have i := p.tokens _ (h.sub h.first)
  have frame := p.rot i.1 i.2
  have k := h.rolled (t := a) p (fun x m => by have := h.lo x m; omega)
  rw [show roll b.n a a = a by simp [roll]] at k
  have vn : (turn b V a).card = 16 := (p.right.roll_card b.pos (Finset.Subset.refl _) _).trans size
  obtain ⟨v,g⟩ := frame.index (k.sub k.first) vn
  have win := g.wheel z (by decide : 0 < 12) (by decide)
  have eq : (turn b P a).card = P.card := p.right.roll_card b.pos h.sub _
  have total : (turn b U a).card = U.card := p.left.roll_card b.pos (Finset.Subset.refl _) _
  by_contra! bad
  have zero := g.rank 0 (by omega)
  rw [g.start] at zero
  have e := (g.run (i := 4) k (by omega)).2
  rw [zero,zero_add] at e
  have rb := r.turned p i
  have rn : (turn b R a).card = R.card := p.left.roll_card b.pos r.sub _
  obtain ⟨j,hj,slot⟩ := rb.slot g (by decide)
  have peak := (g.peak z (by decide : 0 < 12) (by decide) hj rb.sub rb.clear slot).reduce
    (show 5 ≤ (turn b R a).card by omega)
  have lo : 4 ≤ j := by
    by_contra! small
    have hi := g.mono (j+1) 4 (by omega) (by decide)
    have first := peak.first
    rw [g.zero] at e
    simp only [lap,show j+1 < 16 by omega,hj,ite_true] at first
    omega
  refine win.joint (by omega) ?_ lo hj peak
  simpa [lap] using e

theorem close_joint (s : Alignment.Sides A B) (d : Disjoint A B)
    (l : A ⊆ D) (r : B ⊆ D) (z : Low (Sites.board rev D) 12)
    (size : (mids rev B).card = 16) (big : 32 ≤ units A) :
    Parts (lengthsX rev A B) (4+lost A B) ∨
      Parts (lengthsY rev A B) (8+(2*(units B:ℤ)-B.card)) := by
  by_cases cap : ∀ u ∈ armB rev B, (oneBin rev A B u).card ≤ 4
  · left
    apply bins_parts
    intro u i
    have := bin_loss rev A B u
    have := cap u i
    omega
  push Not at cap
  obtain ⟨v,j,many⟩ := cap
  have bin := one_bunch (D := D) s d j
  right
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
  have ny : V.card = 16 := size
  have e : ∀ x ∈ V, x-1 ∈ X rev B ∧ x+1 ∈ X rev B :=
    fun _ a => ⟨(mid_endpoints a).1,(mid_endpoints a).2.1⟩
  have f := reps_card p.right e (show S ⊆ X rev B from Finset.image_mono _ partY_sub)
  have := mid_count rev B
  have eq : (X rev B).card = B.card := X_card _ _
  have ni : (turn b (reps V S) u).card = (reps V S).card :=
    p.right.roll_card b.pos reps_sub _
  have us : U ⊆ X rev A := Finset.image_mono _ (center_sub A)
  obtain ⟨_,left,_⟩ := s
  have less : 16 ≤ units B := by have := limits B; omega
  by_contra! hi
  obtain ⟨a,ha⟩ := p.cluster gap (evenSpace_X left rev) us i (Finset.card_pos.mp (by omega))
  have a0 := inside (head_mem gap.head)
  have fr := p.rot a0.1.le a0.2
  have x : (turn b U u).card = U.card := p.left.roll_card b.pos (Finset.Subset.refl _) _
  have y : (turn b V u).card = V.card := p.right.roll_card b.pos (Finset.Subset.refl _) _
  have rn : (turn b (oneBin rev A B v) u).card = (oneBin rev A B v).card :=
    p.left.roll_card b.pos bin.sub _
  have := fr.joint z ha (by omega) (by omega) (bin.turned p ⟨a0.1.le,a0.2⟩) (rn.symm ▸ many)
  omega

end SquareFold.Swing.Arcs
