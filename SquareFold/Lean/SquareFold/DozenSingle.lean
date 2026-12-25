module

public import SquareFold.DozenFive
public import SquareFold.ArcPhysicalPair

/-! At 30 centers and 16 doubles a bin of ten Y sites
would force a protected boundary at one of its two extremes. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP SquareFold.Units Large
open Sites (Board)
variable {w : Word} {b : Board w} {U V P : Finset ℤ} {t a : ℤ}
    {A B D : Finset (Idx w)} {rev : Bool}


theorem Frame.protected_five (p : Frame b U V t) (z : Limited b 11)
    (h : Cluster U V P a) (n : V.card = 16) (big : 30 ≤ U.card)
    {K : Finset ℤ} (sub : K ⊆ P) (safe : Clear b.n U K)
    (bound : 9 ≤ P.card + K.card) : False := by
  have i := p.tokens _ (h.sub h.first)
  have r := p.rot i.1 i.2
  have k := h.rolled (t := a) p (fun x m => by have := h.lo x m; omega)
  rw [show roll b.n a a = a by simp [roll]] at k
  have vn : (turn b V a).card = 16 := (p.right.roll_card b.pos (Finset.Subset.refl _) _).trans n
  obtain ⟨v,g⟩ := r.index (k.sub k.first) vn
  have eq : (turn b P a).card = P.card := p.right.roll_card b.pos h.sub _
  have f : (turn b K a).card = K.card := p.right.roll_card b.pos (sub.trans h.sub) _
  have total : (turn b U a).card = U.card := p.left.roll_card b.pos (Finset.Subset.refl _) _
  exact g.no_five (K := turn b K a) z k (by omega) (Finset.image_mono _ sub) (safe.roll_at a) (by omega)

theorem dozen_single (s : Alignment.Sides A B) (d : Disjoint A B)
    (l : A ⊆ D) (r : B ⊆ D) (z : Limited (Sites.board rev D) 11)
    (n : (mids rev B).card = 16) (no : units B = 17) (big : 30 ≤ units A) :
    Parts (lengthsY rev A B) 9 := by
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
  have ny : V.card = 16 := n
  have e : ∀ x ∈ V, x-1 ∈ X rev B ∧ x+1 ∈ X rev B :=
    fun _ a => ⟨(mid_endpoints a).1,(mid_endpoints a).2.1⟩
  have f := reps_precise p.right e (show S ⊆ X rev B from Finset.image_mono _ partY_sub)
  have := mid_count rev B
  have eq : (X rev B).card = B.card := X_card _ _
  have ni : (turn b (reps V S) u).card = (reps V S).card :=
    p.right.roll_card b.pos reps_sub _
  have us : U ⊆ X rev A := Finset.image_mono _ (center_sub A)
  have copy := s
  obtain ⟨_,left,_⟩ := copy
  have sub : fullReps V S ⊆ reps V S := full_sub
  have := Finset.card_le_card sub
  have safe : Clear b.n U (fullReps V S) :=
    full_clear s d (Finset.image_mono _ (Finset.filter_subset _ _))
  have nf : (turn b (fullReps V S) u).card = (fullReps V S).card :=
    p.right.roll_card b.pos (sub.trans reps_sub) _
  by_contra! hi
  obtain ⟨a,ha⟩ := p.cluster gap (evenSpace_X left rev) us i (Finset.card_pos.mp (by omega))
  have a0 := inside (head_mem gap.head)
  have fr := p.rot a0.1.le a0.2
  have x : (turn b U u).card = U.card := p.left.roll_card b.pos (Finset.Subset.refl _) _
  have y : (turn b V u).card = V.card := p.right.roll_card b.pos (Finset.Subset.refl _) _
  exact fr.protected_five (K := turn b (fullReps V S) u) z ha (by omega) (by omega)
    (Finset.image_mono _ sub) (safe.roll_at u) (by omega)

end SquareFold.Swing.Arcs
