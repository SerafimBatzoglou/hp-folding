module

public import FccHP.Width

/-! A new pair of black endpoints at most four steps apart must still
delimit one black run. No assumption of connectivity between them. -/
@[expose] public section
namespace FccHP.Fold

variable {w : Word} {f : Fold w} {x y d : Site} {R T : ℕ}

theorem Clear.antipodal (g : f.Clear y) (e : d ∈ dirs)
    (l : y+d ∈ f.opps y) (r : y+ -d ∈ f.opps y) : False := by
  obtain ⟨v,m,h⟩ := g.central l
  have test : ∀ u ∈ dirs, ∀ t ∈ dirs, Touch u t → ¬ Touch u (-t) := by decide +kernel
  have a := h _ l
  have b := h _ r
  rw [← touch_sub y,add_sub_cancel_left] at a b
  exact test _ (mark_adj m) _ e a b

theorem Clear.between (g : f.Clear y) (e : d ∈ dirs)
    (l : y+d ∈ f.black) (r : y+ -d ∈ f.black) : y ∈ f.black := by
  by_contra n
  exact g.antipodal e
    (f.mem_opps.mpr ⟨adj_add e _,fun b => n (b.mpr l)⟩)
    (f.mem_opps.mpr ⟨adj_add (dir_neg e) _,fun b => n (b.mpr r)⟩)

theorem Exit.opp (h : f.Exit d y) (e : d ∈ dirs) : y+d ∈ f.opps y :=
  f.mem_opps.mpr ⟨adj_add e _,fun b => h.2 (b.mp h.1)⟩

theorem Exit.inside (h : f.Exit d y) (e : d ∈ dirs) (g : f.Clear y) :
    y+ -d ∈ f.black := by
  by_contra n
  exact g.antipodal e (h.opp e)
    (f.mem_opps.mpr ⟨adj_add (dir_neg e) _,fun b => n (b.mp h.1)⟩)

/-- Data for an aligned neighborhood after the explicit discards. -/
structure Region (f : Fold w) (R T : ℕ) (d x : Site) : Prop where
  le : R ≤ T
  parallel : f.Parallel R T d x
  clean : f.Clean (R+2) x
  free : ∀ y ∈ box R x, y ∉ (prefixSeeds w 512).image f.pos

theorem Region.clear (a : f.Region R T d x) (m : y ∈ box R x) : f.Clear y :=
  (a.clean.shift (s := 2) m).clear

theorem Region.flip (a : f.Region R T d x) : f.Region R T (-d) x :=
  ⟨a.le,a.parallel.flip,a.clean,a.free⟩

theorem Region.uniform (a : f.Region R T d x) (m : y ∈ box R x) (l : f.Exit d y) :
    f.Uniform (box (3*T+4) x) y d := by
  have e := a.parallel.normal
  obtain ⟨t,k,g⟩ := a.parallel.boundary _ m ⟨_,l.opp e⟩
  rcases k with rfl|rfl
  · exact g
  · have h := (g.pair _ (.start (box_mono m (by have := a.le; omega)))).exit l.1
    exact (h.2 (l.inside e (a.clear m))).elim

theorem Region.inside (a : f.Region R T d x) (m : y ∈ box R x)
    (l : y+d ∈ f.black) (r : y+ -d ∈ f.black) : f.Interior y := by
  have b := (a.clear m).between a.parallel.normal l r
  refine ⟨b,Finset.not_nonempty_iff_eq_empty.mp ?_⟩
  intro o
  rcases a.parallel.next a.le m b o with h|h
  · exact h.2 l
  · exact h.2 r

theorem Region.no_five (a : f.Region R T d x) (m : box 1 y ⊆ box R x)
    (l : y+d ∈ f.black) (r : y+ -d ∈ f.black)
    (u : y+d+d ∈ f.black) (v : y+ -d+ -d ∈ f.black) : False := by
  have t := m (box_refl _ _)
  have h := a.inside t l r
  rcases a.parallel.exit_interior a.le h (a.free _ t) m with b|b
  · exact b.2 u
  · exact b.2 v

/-- Heights are integers in the affine FCC basis, so a normal step
changes the height index by one. The gap counts normal steps between endpoints. -/
structure Column (f : Fold w) (d : Site) (line : ℤ → Site) (l u : ℤ) : Prop where
  width : l+1 ≤ u ∧ u ≤ l+3
  low : f.Exit (-d) (line l)
  high : f.Exit d (line u)
  inner : ∀ i, l < i → i < u → f.Interior (line i)

theorem Region.fill (a : f.Region R T d x) {line : ℤ → Site} {l u : ℤ}
    (step : ∀ i, line (i+1) = line i + d)
    (near : ∀ i, l ≤ i → i ≤ u → box 1 (line i) ⊆ box R x)
    (gap : l ≤ u ∧ u ≤ l+4)
    (low : f.Exit (-d) (line l)) (high : f.Exit d (line u)) : f.Column d line l u := by
  have e := a.parallel.normal
  have back (i : ℤ) : line (i-1) = line i + -d := by
    have h := step (i-1)
    rw [sub_add_cancel] at h
    rw [h,add_neg_cancel_right]
  have clear (i : ℤ) (j : l ≤ i) (k : i ≤ u) := a.clear (near i j k (box_refl _ _))
  have first : line (l+1) ∈ f.black := by
    have b := low.inside (dir_neg e) (clear l le_rfl gap.1)
    rwa [neg_neg,← step] at b
  have last : line (u-1) ∈ f.black := by
    rw [back]
    exact high.inside e (clear u gap.1 le_rfl)
  have pos : l < u := by
    by_contra! m
    have b := high.2
    rw [← step,show u = l by omega] at b
    exact b first
  have short : u ≤ l+3 := by
    by_contra! m
    apply a.no_five (near (l+2) (by omega) (by omega))
    · rw [← step,show l+2+1 = u-1 by omega]; exact last
    · rw [← back,show l+2-1 = l+1 by omega]; exact first
    · rw [← step,← step,show l+2+1+1 = u by omega]; exact high.1
    · rw [← back,← back,show l+2-1-1 = l by omega]; exact low.1
  have full (i : ℤ) (j : l ≤ i) (k : i ≤ u) : line i ∈ f.black := by
    rcases (show i = l ∨ i = l+1 ∨ i = u-1 ∨ i = u by omega) with rfl|rfl|rfl|rfl
    · exact low.1
    · exact first
    · exact last
    · exact high.1
  refine ⟨⟨by omega,short⟩,low,high,?_⟩
  intro i j k
  apply a.inside (near i j.le k.le (box_refl _ _))
  · rw [← step]; exact full _ (by omega) (by omega)
  · rw [← back]; exact full _ (by omega) (by omega)

end FccHP.Fold
