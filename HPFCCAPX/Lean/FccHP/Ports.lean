module

public import FccHP.Observe

/-! The possible steps to another P from an outward peak. A lateral
step within the layer must use one of the two axial neighbors. -/
@[expose] public section
namespace FccHP
variable {w : Word} {f : Fold w} {d v p q r : Site}

theorem Frame.directions (b : Frame d v p q) (u : r ∈ dirs) :
    r = d ∨ r = -d ∨ r = v ∨ r = -v ∨ r-d ∈ dirs ∨ r+d ∈ dirs := by
  have test : ∀ a ∈ dirs, ∀ c ∈ dirs, ¬ Touch a c → ¬ Touch a (-c) →
      ∀ t ∈ dirs, t = a ∨ t = -a ∨ t = c ∨ t = -c ∨ t-a ∈ dirs ∨ t+a ∈ dirs := by
    decide +kernel
  exact test _ b.normal _ b.axis b.orth b.orth' _ u

namespace Fold
variable {N : ℕ} {z j : ℤ} {y : Site}

def Sole (f : Fold w) (d y : Site) := y ∉ f.black ∧ f.opps y = {y-d}

namespace Sole
variable {x : Site}

theorem base (h : f.Sole d y) : y-d ∈ f.black := by
  have b : y-d ∈ f.opps y := by rw [h.2]; exact Finset.mem_singleton_self _
  by_contra n
  exact (f.mem_opps.mp b).2 (iff_of_false h.1 n)

theorem force (h : f.Sole d y) (m : x ∈ f.black) (e : Adj y x) : x = y-d := by
  have b := f.mem_opps.mpr (show Adj y x ∧ f.Opp y x from ⟨e,fun l => h.1 (l.mpr m)⟩)
  rwa [h.2,Finset.mem_singleton] at b

theorem no_back (a : f.Sole d x) (b : f.Sole d y) (e : Adj x y) : y-x+d ∉ dirs := by
  intro g
  have t : Adj y (x-d) := by
    rw [Adj,show x-d-y = -(y-x+d) by abel]
    exact dir_neg g
  exact (Adj.ne e) (sub_left_inj.mp (b.force a.base t))

theorem parallel (h : Frame d v p q) (a : f.Sole d x) (b : f.Sole d y) (e : Adj x y) :
    y = x+v ∨ y = x-v := by
  rcases h.directions e with u|u|u|u|u|u
  · have eq : y-d = x := by rw [← u]; abel
    exact (a.1 (eq ▸ b.base)).elim
  · have eq : x-d = y := by rw [show d = -(y-x) by rw [u,neg_neg]]; abel
    exact (b.1 (eq ▸ a.base)).elim
  · exact .inl (by rw [← u]; abel)
  · exact .inr (by rw [sub_eq_add_neg,← u]; abel)
  · have eq : x-y+d = -(y-x-d) := by abel
    exact (b.no_back a (adj_symm e) (eq.symm ▸ dir_neg u)).elim
  · exact (a.no_back b e u).elim

theorem unique {s : Site} (a : f.Sole d x) (b : f.Sole s x) : d = s := by
  have eq := Finset.singleton_inj.mp (a.2.symm.trans b.2)
  exact sub_right_inj.mp eq

theorem opposite (h : Frame d v p q) (a : f.Sole d x) (b : f.Sole (-d) y) (e : Adj x y)
    (left : f.Sole d (x-v)) (right : f.Sole d (x+v)) :
    y = x+d ∨ y = x+p ∨ y = x+p-v ∨ y = x+q ∨ y = x+q-v := by
  rcases h.directions e with u|u|u|u|u|u
  · exact .inl (by rw [← u]; abel)
  · have eq : x-d = y := by rw [show d = -(y-x) by rw [u,neg_neg]]; abel
    exact (b.1 (eq ▸ a.base)).elim
  · have eq : x+v = y := by rw [← u]; abel
    rw [eq] at right
    exact (dir_ne_neg h.normal (right.unique b)).elim
  · have eq : x-v = y := by rw [sub_eq_add_neg,← u]; abel
    rw [eq] at left
    exact (dir_ne_neg h.normal (left.unique b)).elim
  · right
    exact (h.pairs x).cases (mem_common.mpr ⟨e,by rw [Adj,show y-(x+d) = y-x-d by abel]; exact u⟩)
  · have step : Adj y (x-d) := by
      rw [Adj,show x-d-y = -(y-x+d) by abel]
      exact dir_neg u
    have eq := b.force a.base step
    have bad : y-x = -d-d := by rw [show y = x-d-d by rw [eq]; abel]; abel
    have test : ∀ a ∈ dirs, -a-a ∉ dirs := by decide +kernel
    exact (test d h.normal (bad ▸ (show y-x ∈ dirs from e))).elim

end Sole
end Fold
end FccHP
