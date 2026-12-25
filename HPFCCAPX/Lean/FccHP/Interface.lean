module

public import FccHP.Component

/-! Uniform black-to-white translation on every clean-box interface,
including components with no bends. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {x y d z t : Site} {r : ℕ} {B : Finset Site}

def Clique (f : Fold w) (x : Site) :=
  ∀ i ∈ f.opps x, ∀ j ∈ f.opps x, Touch i j

theorem Clique.reflected (cl : f.Clique x) (o : y ∈ f.opps x) (m : x+d ∈ f.opps x) :
    y-d ∈ f.opps y := by
  obtain ⟨xy,c⟩ := f.mem_opps.mp o
  have hd : d ∈ dirs := by
    have h := (f.mem_opps.mp m).1
    rwa [Adj,add_sub_cancel_left] at h
  rcases cl _ m _ o with e|e
  · have s : y-d = x := by rw [e,add_sub_cancel_right]
    rw [s]
    exact f.opps_symm o
  · have e' : Adj d (y-x) := by
      rw [← adj_sub x] at e
      rwa [add_sub_cancel_left] at e
    have no : ¬ Touch (x+d) (y-d) := by
      have finite : ∀ u ∈ dirs, ∀ v ∈ dirs, Adj u v → ¬ Touch u (v-u) := by decide +kernel
      rw [← touch_sub x,add_sub_cancel_left,show y-d-x = y-x-d by abel]
      exact finite _ hd _ xy e'
    have hit : Adj x (y-d) := by
      rw [Adj,show y-d-x = y-x-d by abel]
      exact e'
    have a : Adj y (y-d) := by
      rw [sub_eq_add_neg]
      exact adj_add (dir_neg hd) _
    rcases c.either (y-d) with l|l
    · exact (no (cl _ m _ (f.mem_opps.mpr ⟨hit,l⟩))).elim
    · exact f.mem_opps.mpr ⟨a,l⟩

theorem Clique.move (cl : f.Clique x) (o : y ∈ f.opps x) (m : f.Paired d x) :
    f.Paired d y := by
  have e := (f.mem_opps.mp o).2
  constructor
  · intro hy
    have hx : x ∉ f.black := fun hx => e (iff_of_true hx hy)
    have t := cl.reflected (d := -d) o (by rw [← sub_eq_add_neg]; exact m.2 hx)
    rwa [sub_neg_eq_add] at t
  · intro hy
    have hx : x ∈ f.black := by
      by_contra n
      exact e (iff_of_false n hy)
    exact cl.reflected o (m.1 hx)

theorem cliques_pair (all : ∀ y, f.Reach B x y → f.Clique y)
    (o : t ∈ f.opps x) :
    ∀ z, f.Reach B x z → f.Paired (f.orient x (t-x)) z := by
  intro z h
  induction h with
  | start =>
    have e := (f.mem_opps.mp o).1
    have i : f.Opp x (x+(t-x)) := by
      rw [show x+(t-x) = t by abel]
      exact (f.mem_opps.mp o).2
    exact (paired_edge (x := x) e Iff.rfl i).1
  | step a _ m ih => exact (all _ a).move m ih

/-- Every connected mixed component in a cube of radius r has a single
orientation of the translation. A radius 25r+5 around the cube center
suffices, without a bound on the number of mixed steps. -/
theorem interface (c : f.Clean (25*r+5) z) (o : t ∈ f.opps x) :
    ∃ d ∈ dirs, ∀ y, f.Reach (box r z) x y → f.Paired d y := by
  by_cases all : ∀ y, f.Reach (box r z) x y → f.Clique y
  · exact ⟨_,f.orient_dir x (f.mem_opps.mp o).1,cliques_pair all o⟩
  push Not at all
  obtain ⟨y,a,no⟩ := all
  have g : f.Clean (12*(2*r)+5) y := c.shift a.mem
  obtain ⟨u,m,e⟩ : ∃ u ∈ f.marks y, f.opps y = fan y u := by
    unfold Clique at no
    obtain ⟨i,h'⟩ := not_forall.mp no
    obtain ⟨hi,n⟩ := not_imp.mp h'
    obtain ⟨j,hj'⟩ := not_forall.mp n
    obtain ⟨hj,bad⟩ := not_imp.mp hj'
    exact g.clear.separated hi hj bad
  refine ⟨_,f.orient_dir y (mark_adj m),fun l h => ?_⟩
  have sub : box r z ⊆ box (2*r) y := by
    intro k hk
    exact box_mono (box_add (box_symm a.mem) hk) (by omega)
  exact bend_component (mark_adj m) e g ((a.symm.trans h).mono sub)

end FccHP.Fold
