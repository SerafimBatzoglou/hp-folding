module

public import FccHP.Gates

/-! At a local maximum, both directions out of the row use black.
The white site is then forced to be a one-mark endpoint. At a local
minimum the statement is reversed. -/
@[expose] public section
namespace FccHP.Fold

variable {w : Word} {f : Fold w} {N : ℕ} {x y : Site}

theorem Good.sole_mark (g : f.Good x) (e : f.opps x = {y}) :
    f.marks x = {y} := by
  have o : y ∈ f.opps x := by rw [e]; exact Finset.mem_singleton_self _
  obtain ⟨v,l,_⟩ := g.covers o
  have m := f.marks_subset x
  rw [e] at m
  have k := Finset.mem_singleton.mp (m l)
  exact Finset.Subset.antisymm m (Finset.singleton_subset_iff.mpr (k ▸ l))

namespace Panel
variable (a : f.Panel N) {z j : ℤ}

def Peak (z : ℤ) := a.height z = a.height (z-1) ∧ a.height (z+1) = a.height z-1
def Valley (z : ℤ) := a.height z = a.height (z-1)-1 ∧ a.height (z+1) = a.height z

theorem clean_base (sz : Small N z) (sj : Small N j) : f.Clean 4 (a.base z j) :=
  a.clean.shift (a.frame.grid_box a.origin sz sj (a.slope.control a.start sz))

theorem clean_outer (sz : Small N z) (sj : Small N j) : f.Clean 3 (a.outer z j) :=
  (a.clean_base sz sj).shift (adj_box (adj_add a.frame.normal _))

theorem peak_ports (h : a.Peak z) (j : ℤ) :
    a.up z j = a.base z j ∧ a.down z j = a.base z j := by
  unfold Peak at h
  rw [up,down,ite_eq_right (by omega),ite_eq_left h.1]
  exact ⟨rfl,rfl⟩

theorem valley_ports (h : a.Valley z) (j : ℤ) :
    a.up z j = a.outer z j ∧ a.down z j = a.outer z j := by
  unfold Valley at h
  rw [up,down,ite_eq_left h.2,ite_eq_right (by omega)]
  exact ⟨rfl,rfl⟩

theorem peak (sz : -(N : ℤ) < z ∧ z < N) (sj : -(N : ℤ) < j ∧ j < N)
    (h : a.Peak z) : f.opps (a.outer z j) = {a.base z j} := by
  have e := f.opps_symm (a.mixed (z := z) (j := j) (by unfold Small; omega) (by unfold Small; omega))
  have ne := Adj.ne (f.mem_opps.mp e).1
  refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr e)
  intro y o
  rw [Finset.mem_singleton]
  obtain ⟨u,l⟩ := a.peak_ports h j
  rcases a.step sz sj (.inr rfl) o with k|⟨k,_⟩|⟨k,_⟩
  · exact k.resolve_right (fun t => adj_irrefl _ (t ▸ (f.mem_opps.mp o).1))
  · exact (ne (k.trans u)).elim
  · exact (ne (k.trans l)).elim

theorem valley (sz : -(N : ℤ) < z ∧ z < N) (sj : -(N : ℤ) < j ∧ j < N)
    (h : a.Valley z) : f.opps (a.base z j) = {a.outer z j} := by
  have e := a.mixed (z := z) (j := j) (by unfold Small; omega) (by unfold Small; omega)
  have ne := Adj.ne (f.mem_opps.mp e).1
  refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr e)
  intro y o
  rw [Finset.mem_singleton]
  obtain ⟨u,l⟩ := a.valley_ports h j
  rcases a.step sz sj (.inl rfl) o with k|⟨k,_⟩|⟨k,_⟩
  · exact k.resolve_left (fun t => adj_irrefl _ (t ▸ (f.mem_opps.mp o).1))
  · exact (ne (k.trans u)).elim
  · exact (ne (k.trans l)).elim

theorem peak_mark (sz : -(N : ℤ) < z ∧ z < N) (sj : -(N : ℤ) < j ∧ j < N)
    (h : a.Peak z) : f.marks (a.outer z j) = {a.base z j} :=
  (a.clean_outer (by unfold Small; omega) (by unfold Small; omega)).here.sole_mark
    (a.peak sz sj h)

theorem valley_mark (sz : -(N : ℤ) < z ∧ z < N) (sj : -(N : ℤ) < j ∧ j < N)
    (h : a.Valley z) : f.marks (a.base z j) = {a.outer z j} :=
  (a.clean_base (by unfold Small; omega) (by unfold Small; omega)).here.sole_mark
    (a.valley sz sj h)

end Panel
end FccHP.Fold
