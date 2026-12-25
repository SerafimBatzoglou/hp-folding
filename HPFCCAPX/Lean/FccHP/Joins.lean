module

public import FccHP.Ports

/-! A pair of neighboring P tips. Force their common normal with the
same exclusion set as in the strip proof, even across different slabs. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {N R T : ℕ} {x d e y : Site}
  {z j : ℤ} {seeds : Finset Site}

theorem Parallel.sole (h : f.Parallel R T d x) (le : R ≤ T)
    (near : y ∈ box R x) (p : f.Sole e y) : e = d ∨ e = -d := by
  have o : (f.opps y).Nonempty := by rw [p.2]; exact Finset.singleton_nonempty _
  obtain ⟨g,eq,k⟩ := h.boundary y near o
  have hit := (k.pair _ (.start (box_mono near (by omega)))).2 p.1
  rw [p.2,Finset.mem_singleton,sub_right_inj] at hit
  rwa [hit] at eq

namespace Panel
variable (a : f.Panel N)

theorem peak_sole (sz : -(N : ℤ) < z ∧ z < N) (sj : -(N : ℤ) < j ∧ j < N)
    (pk : a.Peak z) : f.Sole a.normal (a.outer z j) := by
  refine ⟨(a.colors (by unfold Small; omega) (by unfold Small; omega)).2,?_⟩
  rw [a.peak sz sj pk,outer,add_sub_cancel_right]

theorem peak_normal (le : 6*(2*R+1) ≤ T) (room : 3*N+4 ≤ R)
    (out : a.origin ∉ f.stripZone seeds R T)
    (sz : -(N : ℤ) < z ∧ z < N) (sj : -(N : ℤ) < j ∧ j < N) (pk : a.Peak z) :
    f.Parallel R T a.normal a.origin := by
  have m : Small N z := by unfold Small; omega
  have l : Small N j := by unfold Small; omega
  have b : f.BendAt a.normal (a.base z j) :=
    ⟨(a.colors m l).1,a.mixed m l,.inr (a.peak sz sj pk)⟩
  obtain ⟨d,h,_,g⟩ := nearby_parallel le out (box_mono (a.base_near m l) (by omega)) (b.site ((a.clean_base m l).shrink (by omega)))
  have r : f.Parallel R T d a.origin := ⟨h,g⟩
  rcases r.sole (by omega) (box_mono (a.outer_near m l) (by omega)) (a.peak_sole sz sj pk) with u|u
  · rwa [u]
  · rw [u]; exact r.flip

def Across (x y : Site) :=
  y = x+a.normal ∨ y = x+a.forward ∨ y = x+a.forward-a.axis ∨
    y = x+a.backward ∨ y = x+a.backward-a.axis

theorem pp_join (le : 6*(2*R+1) ≤ T) (room : 3*N+4 ≤ R)
    (out : a.origin ∉ f.stripZone seeds R T)
    (sz : -(N : ℤ) < z ∧ z < N) (sj : -(N : ℤ)+1 < j ∧ j < (N : ℤ)-1)
    (pk : a.Peak z) (edge : Adj (a.outer z j) y) (other : f.Sole e y) :
    (e = a.normal ∧ (y = a.outer z (j+1) ∨ y = a.outer z (j-1))) ∨
    (e = -a.normal ∧ a.Across (a.outer z j) y) := by
  have h := a.peak_normal le room out sz (j := j) (by omega) pk
  have g := a.peak_sole sz (j := j) (by omega) pk
  have near := a.outer_near (z := z) (j := j) (by unfold Small; omega) (by unfold Small; omega)
  have right : a.outer z (j+1) = a.outer z j+a.axis := by rw [outer,outer,base_axial]; abel
  have left : a.outer z (j-1) = a.outer z j-a.axis := by rw [outer,outer,base_prev]; abel
  rcases h.sole (by omega) (box_mono (box_add near (adj_box edge)) (by omega)) other with eq|eq
  · subst e
    left
    rw [right,left]
    exact ⟨rfl,g.parallel a.frame other edge⟩
  · subst e
    right
    exact ⟨rfl,g.opposite a.frame other edge
      (by rw [← left]; exact a.peak_sole sz (by omega) pk)
      (by rw [← right]; exact a.peak_sole sz (by omega) pk)⟩

end Panel
end FccHP.Fold
