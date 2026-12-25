module

public import FccHP.ForceBend

/-! The two ends of a black run through an unmarked H. -/
@[expose] public section
namespace FccHP.Fold

variable {w : Word} {f : Fold w} {x y z d v p q : Site} {B : Finset Site} {R T : ℕ}

def Exit (f : Fold w) (d y : Site) := y ∈ f.black ∧ y+d ∉ f.black

theorem Interior.neighbor (a : f.Interior x) (e : Adj x y) : y ∈ f.black := by
  by_contra n
  have o : y ∈ f.opps x := f.mem_opps.mpr ⟨e,fun h => n (h.mp a.1)⟩
  rw [a.2] at o
  exact Finset.notMem_empty _ o

theorem Interior.no_exit (a : f.Interior x) (e : d ∈ dirs) : ¬ f.Exit d x :=
  fun h => h.2 (a.neighbor (adj_add e _))

theorem Paired.exit (a : f.Paired d x) (b : x ∈ f.black) : f.Exit d x :=
  ⟨b,fun h => (f.mem_opps.mp (a.1 b)).2 (iff_of_true b h)⟩

theorem Uniform.project (a : f.Uniform B z d) (k : d ∈ dirs)
    (r : f.Reach B z y) (b : y ∈ f.black) (m : box (1+1) y ⊆ B)
    (g : f.Interior x) (e : Adj y x) : f.Exit d (x+d) := by
  obtain ⟨v,p,q,t⟩ := Frame.exists_frame k
  have left : y+d ∉ f.black := ((a.pair _ r).exit b).2
  have lateral {u i j : Site} (frame : Frame d u i j) (eq : x-y = u) : False := by
    have l : x = y+u := by rw [← eq]; abel
    obtain ⟨bx,r'⟩ := a.axial frame r m b
    rw [← l] at bx r'
    exact g.no_exit k ((a.pair _ r').exit bx)
  rcases t.axial_cases e with h|h|h|h|h|h
  · exact (lateral t h).elim
  · exact (lateral t.reverse h).elim
  · have l : y+d = x := by rw [← h]; abel
    exact (left (l.symm ▸ g.1)).elim
  · have l : x+d = y := by rw [show x = -d+y by rw [← h]; abel]; abel
    rw [l]
    exact (a.pair _ r).exit b
  · have l := (mem_common.mp (h.common y)).2
    rw [show y+(x-y) = x by abel] at l
    exact (left (g.neighbor (adj_symm l))).elim
  · obtain ⟨u,l⟩ := a.hop_step h.reverse r b (fun _ j => m (box_mono j (by decide)))
    have eq : f.hop d (d- -(x-y)) y = x+d := by
      rw [hop,show y+(d- -(x-y)) = x+d by abel,ite_eq_left (g.neighbor (adj_add k x))]
    rw [eq] at u l
    exact (a.pair _ l).exit u

/-- Shared orientation on every mixed component in the inner box. -/
structure Parallel (f : Fold w) (R T : ℕ) (d x : Site) : Prop where
  normal : d ∈ dirs
  boundary : ∀ z ∈ box R x, (f.opps z).Nonempty →
    ∃ e, (e = d ∨ e = -d) ∧ f.Uniform (box (3*T+4) x) z e

theorem Parallel.flip (a : f.Parallel R T d x) : f.Parallel R T (-d) x := by
  refine ⟨dir_neg a.normal,?_⟩
  intro z near o
  obtain ⟨e,k,j⟩ := a.boundary _ near o
  exact ⟨e,by rw [neg_neg]; exact k.symm,j⟩

theorem Parallel.next (a : f.Parallel R T d x) (le : R ≤ T) (near : y ∈ box R x)
    (b : y ∈ f.black) (o : (f.opps y).Nonempty) : f.Exit d y ∨ f.Exit (-d) y := by
  obtain ⟨e,k,j⟩ := a.boundary _ near o
  have g := (j.pair _ (.start (box_mono near (by omega)))).exit b
  rcases k with rfl|rfl
  · exact .inl g
  · exact .inr g

theorem Parallel.project (a : f.Parallel R T d x) (le : R ≤ T) (near : y ∈ box R x)
    (b : y ∈ f.black) (o : (f.opps y).Nonempty) (g : f.Interior z)
    (e : Adj y z) : f.Exit d (z+d) ∨ f.Exit (-d) (z+ -d) := by
  obtain ⟨u,k,j⟩ := a.boundary _ near o
  have h : u ∈ dirs := by rcases k with rfl|rfl; exact a.normal; exact dir_neg a.normal
  have l := j.project h (.start (box_mono near (by omega))) b
    (fun _ i => box_mono (box_add near i) (by omega)) g e
  rcases k with rfl|rfl
  · exact .inl l
  · exact .inr l

theorem Parallel.exit_interior (a : f.Parallel R T d x) (le : R ≤ T)
    (g : f.Interior y) (s : y ∉ (prefixSeeds w 512).image f.pos) (m : box 1 y ⊆ box R x) :
    f.Exit d (y+d) ∨ f.Exit (-d) (y+ -d) := by
  obtain ⟨i,rfl,u⟩ := g.prefix s
  obtain ⟨j,k,b,o⟩ := f.prefix_head u (by decide)
  have e := f.step i j k
  exact a.project le (m (adj_box e)) b o g (adj_symm e)

end FccHP.Fold
