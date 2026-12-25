module

public import SquareFold.NestedBins
public import SquareFold.CloseSingle

/-! Represented midpoints have no coincident center. This allows the
stronger closed count at the last rank of an empty interval. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP Near SquareFold.Units Large
open Sites (Board)
variable {w : Word} {b : Board w} {U V P : Finset ℤ} {t a : ℤ}
    {n m top j : ℕ} {v : ℕ → ℤ}

def EmptyStop (n m top j : ℕ) : Prop :=
  ∀ {X Y : ℕ → ℕ}, Wheel X Y n m top → NoRoutes X Y (fun _ _ => 0) n top →
    Y j ≤ X 0 → False

theorem Frame.disjoint_turn (p : Frame b U V t) (s : P ⊆ V) (d : Disjoint U P) (z : ℤ) :
    Disjoint (turn b U z) (turn b P z) := by
  rw [Finset.disjoint_left]
  intro x i k
  obtain ⟨y,h,rfl⟩ := Finset.mem_image.mp i
  obtain ⟨r,l,e⟩ := Finset.mem_image.mp k
  have := p.sites _ h
  have := p.tokens _ (s l)
  have ne : y ≠ r := fun a => Finset.disjoint_left.mp d h (a.symm ▸ l)
  unfold roll at e
  split_ifs at e <;> omega

theorem Indexed.closed_run (p : Indexed b U V t n v) (group : Cluster U V P t)
    (d : Disjoint U P) (small : j < P.card) :
    afterAt U v j ≤ loadAt U v 0 := by
  let y := P.max' ⟨t,group.first⟩
  have mem : y ∈ P := P.max'_mem _
  have hi := Finset.mem_range.mp (count_mem (group.sub mem))
  rw [p.size] at hi
  have zero := p.rank 0 (by omega)
  rw [p.start] at zero
  have mid := p.mid (i := 0) (by omega) hi
  rw [p.at_count (group.sub mem),p.start] at mid
  have sub : P ⊆ middle V t y := fun x h =>
    Finset.mem_filter.mpr ⟨group.sub h,group.lo x h,Finset.le_max' _ _ h⟩
  have := Finset.card_le_card sub
  have hi' := p.le (i := j) (by omega) hi.le
  rw [p.at_count (group.sub mem)] at hi'
  rw [loadAt,p.start]
  apply Finset.card_le_card
  intro x h
  obtain ⟨i,k⟩ := Finset.mem_filter.mp h
  have ne : x ≠ y := fun a => Finset.disjoint_left.mp d i (a.symm ▸ mem)
  exact Finset.mem_filter.mpr ⟨i,(group.flat _ mem x i).mp (by omega)⟩

theorem Frame.empty_bound (p : Frame b U V t) (z : Low b top) (g : Cluster U V P a)
    (d : Disjoint U P) (size : n ≤ V.card) (big : m ≤ U.card)
    (pos : 0 < top) (many : top+1 < n) (fit : j < n) (stop : EmptyStop n m top j) :
    P.card ≤ j := by
  by_contra! bad
  obtain ⟨R,rP,rn⟩ := Finset.exists_subset_card_eq bad
  obtain ⟨T,rT,tV,tn⟩ := Finset.exists_subsuperset_card_eq (rP.trans g.sub)
    (show R.card ≤ n by omega) size
  obtain ⟨S,sU,sn⟩ := Finset.exists_subset_card_eq big
  have ne : R.Nonempty := Finset.card_pos.mp (by omega)
  let u := R.min' ne
  have mem : u ∈ R := R.min'_mem _
  have r : Cluster S T R u :=
    ⟨rT,mem,fun _ h => Finset.min'_le _ _ h,fun _ h _ k =>
      (g.flat _ (rP h) _ (sU k)).trans (g.flat _ (rP mem) _ (sU k)).symm⟩
  have pr := p.thin sU tV
  have i := pr.tokens u (rT mem)
  have f := pr.rot i.1 i.2
  have c := r.rolled (t := u) pr (fun _ h => by have := r.lo _ h; omega)
  rw [show roll b.n u u = u by simp [roll]] at c
  have sep := pr.disjoint_turn rT (Disjoint.mono sU rP d) u
  have vs : (turn b T u).card = n := (pr.right.roll_card b.pos (Finset.Subset.refl _) _).trans tn
  obtain ⟨v,h⟩ := f.index (c.sub c.first) vs
  have rs : (turn b R u).card = R.card := pr.right.roll_card b.pos rT _
  have total : (turn b S u).card = m := (pr.left.roll_card b.pos (Finset.Subset.refl _) _).trans sn
  have flat := h.closed_run c sep (j := j) (by omega)
  have wheel := h.wheel z pos many
  have no := h.plain_routes z
  rw [← total] at stop
  apply stop wheel no
  simpa only [lap,ite_eq_left fit,ite_eq_left (show 0 < n by omega)] using flat

variable {A B D : Finset (Idx w)} {rev : Bool}

theorem nested_reps (s : Alignment.Sides A B) (d : Disjoint A B)
    (l : A ⊆ D) (r : B ⊆ D) (z : Low (Sites.board rev D) top)
    (size : n ≤ (mids rev B).card) (big : m ≤ units A)
    (pos : 0 < top) (many : top+1 < n) (fit : j < n)
    (stop : EmptyStop n m top j) :
    ∀ u ∈ armA rev A, (reps (mids rev B) (X rev (partY rev A B u))).card ≤ j := by
  intro u i
  let b := Sites.board rev D
  let U := X rev (centers A)
  let V := mids rev B
  let S := X rev (partY rev A B u)
  have p : Frame b U V (start w rev) := physical s d l r rev
  have gap : Arc.Gap (X rev A) S u := Arc.actual_gap d i
  have nx : U.card = units A := by unfold U; rw [X_card,center_card]
  have ny : V.card = (mids rev B).card := rfl
  have ni : (turn b (reps V S) u).card = (reps V S).card :=
    p.right.roll_card b.pos reps_sub _
  have us : U ⊆ X rev A := Finset.image_mono _ (center_sub A)
  obtain ⟨_,left,_⟩ := s
  change (reps V S).card ≤ j
  by_contra! hi
  obtain ⟨a,ha⟩ := p.cluster gap (evenSpace_X left rev) us i (Finset.card_pos.mp (by omega))
  have a0 := inside (head_mem gap.head)
  have fr := p.rot a0.1.le a0.2
  have x : (turn b U u).card = U.card := p.left.roll_card b.pos (Finset.Subset.refl _) _
  have y : (turn b V u).card = V.card := p.right.roll_card b.pos (Finset.Subset.refl _) _
  have dis : Disjoint U (reps V S) := by
    rw [Finset.disjoint_left]
    intro x xi m
    obtain ⟨_,_,_,h⟩ := near_rep gap m
    exact (h x (us xi)).2 rfl
  have sep := p.disjoint_turn reps_sub dis u
  have := fr.empty_bound z ha sep (by omega) (by omega) pos many fit stop
  omega

theorem nested_single (s : Alignment.Sides A B) (d : Disjoint A B)
    (l : A ⊆ D) (r : B ⊆ D) (z : Low (Sites.board rev D) top)
    (size : n ≤ (mids rev B).card) (big : m ≤ units A)
    (pos : 0 < top) (many : top+1 < n) (fit : j < n)
    (stop : EmptyStop n m top j) :
    Parts (lengthsY rev A B) (2*(j:ℤ)+units B-(mids rev B).card) := by
  apply bins_parts
  intro u i
  let b := Sites.board rev D
  let V := mids rev B
  let S := X rev (partY rev A B u)
  have p : Frame b (X rev (centers A)) V (start w rev) := physical s d l r rev
  have ns : S.card = outY rev A B u := X_card _ _
  have ny : V.card = (mids rev B).card := rfl
  have e : ∀ x ∈ V, x-1 ∈ X rev B ∧ x+1 ∈ X rev B :=
    fun _ a => ⟨(mid_endpoints a).1,(mid_endpoints a).2.1⟩
  have f := reps_card p.right e (show S ⊆ X rev B from Finset.image_mono _ partY_sub)
  have := mid_count rev B
  have eq : (X rev B).card = B.card := X_card _ _
  have := nested_reps s d l r z size big pos many fit stop u i
  change (reps V S).card ≤ j at this
  omega

end SquareFold.Swing.Arcs
