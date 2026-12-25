module

public import SquareFold.WideArcPhysical
public import SquareFold.CloseGaps

/-! Transfer a prefix exclusion to an arbitrary bin of isolated sites. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP SquareFold.Units Large Near
open Sites (Board)
variable {w : Word} {b : Board w} {U V P : Finset ℤ} {t a : ℤ}
    {A B D : Finset (Idx w)} {rev : Bool}

def RejectGap (n top m j : ℕ) : Prop :=
  ∀ {x y}, CloseWindows x y n top → x 0 + m ≤ x n → x j = x 0 → False

variable {n top m j : ℕ}

theorem Frame.close_reps (p : Frame b U V t) (z : Low b top) (h : Cluster U V P a)
    (size : V.card = n) (big : m ≤ U.card) (many : top < n)
    (stop : RejectGap n top m j) : P.card ≤ j := by
  have i := p.tokens _ (h.sub h.first)
  have r := p.rot i.1 i.2
  have k := h.rolled (t := a) p (fun x m => by have := h.lo x m; omega)
  rw [show roll b.n a a = a by simp [roll]] at k
  have vn : (turn b V a).card = n := (p.right.roll_card b.pos (Finset.Subset.refl _) _).trans size
  obtain ⟨v,g⟩ := r.index (k.sub k.first) vn
  have win := g.close_windows z many
  have eq : (turn b P a).card = P.card := p.right.roll_card b.pos h.sub _
  have total : (turn b U a).card = U.card := p.left.roll_card b.pos (Finset.Subset.refl _) _
  by_contra! bad
  have zero := g.rank 0 (by omega)
  rw [g.start] at zero
  have e := (g.run (i := j) k (by omega)).2
  rw [zero,zero_add] at e
  exact stop win (by rw [g.zero,g.total,total]; omega) e

theorem close_single (s : Alignment.Sides A B) (d : Disjoint A B)
    (l : A ⊆ D) (r : B ⊆ D) (z : Low (Sites.board rev D) top)
    (size : (mids rev B).card = n) (big : m ≤ units A) (many : top < n)
    (stop : RejectGap n top m j) :
    Parts (lengthsY rev A B) (2*(j:ℤ)+units B-n) := by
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
  have ny : V.card = n := size
  have e : ∀ x ∈ V, x-1 ∈ X rev B ∧ x+1 ∈ X rev B :=
    fun _ a => ⟨(mid_endpoints a).1,(mid_endpoints a).2.1⟩
  have f := reps_card p.right e (show S ⊆ X rev B from Finset.image_mono _ partY_sub)
  have := mid_count rev B
  have eq : (X rev B).card = B.card := X_card _ _
  have ni : (turn b (reps V S) u).card = (reps V S).card :=
    p.right.roll_card b.pos reps_sub _
  have us : U ⊆ X rev A := Finset.image_mono _ (center_sub A)
  obtain ⟨_,left,_⟩ := s
  have less : n ≤ units B := by have := limits B; omega
  by_contra! hi
  obtain ⟨a,ha⟩ := p.cluster gap (evenSpace_X left rev) us i (Finset.card_pos.mp (by omega))
  have a0 := inside (head_mem gap.head)
  have fr := p.rot a0.1.le a0.2
  have x : (turn b U u).card = U.card := p.left.roll_card b.pos (Finset.Subset.refl _) _
  have y : (turn b V u).card = V.card := p.right.roll_card b.pos (Finset.Subset.refl _) _
  have := fr.close_reps z ha (by omega) (by omega) many stop
  omega

theorem gap_limits :
    RejectGap 17 12 31 4 ∧ RejectGap 16 12 32 5 ∧
    RejectGap 16 12 30 6 ∧ RejectGap 15 12 31 7 :=
  ⟨CloseWindows.g13_17_31, CloseWindows.g13_16_32,
    CloseWindows.g13_16_30, CloseWindows.g13_15_31⟩

end SquareFold.Swing.Arcs
