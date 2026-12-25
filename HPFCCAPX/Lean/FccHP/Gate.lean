module

public import FccHP.Joins

/-! Record a particular P index on a peak of a panel, with enough
room to apply the axial and normal alternatives to an actual PP bond. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {R T k M N : ℕ} {i j : Idx w} {S : Finset (Idx w)}
  {x : Site}

structure Gate (f : Fold w) (S : Finset (Idx w)) (R T N : ℕ) (i : Idx w) where
  face : f.Panel N
  z : ℤ
  axial : ℤ
  peak : face.Peak z
  row : -(N : ℤ) < z ∧ z < N
  margin : -(N : ℤ)+1 < axial ∧ axial < (N : ℤ)-1
  site : f.pos i = face.outer z axial
  outside : face.origin ∉ f.stripZone (S.image f.pos) R T

namespace Gate
variable (g : f.Gate S R T N i)

theorem sole : f.Sole g.face.normal (f.pos i) := by
  rw [g.site]
  exact g.face.peak_sole g.row (by have := g.margin; omega) g.peak

theorem join (h : f.Gate S R T N j) (le : 6*(2*R+1) ≤ T) (room : 3*N+4 ≤ R)
    (edge : Along i j) :
    (h.face.normal = g.face.normal ∧
      (f.pos j = g.face.outer g.z (g.axial+1) ∨ f.pos j = g.face.outer g.z (g.axial-1))) ∨
    (h.face.normal = -g.face.normal ∧ g.face.Across (f.pos i) (f.pos j)) := by
  have e := f.adj_of_along edge
  rw [g.site] at e ⊢
  exact g.face.pp_join le room g.outside g.row g.margin g.peak e h.sole

end Gate

theorem piece_near (f : Fold w) {b : Piece w k M} (attach : b.finish ∈ bonded i) :
    f.pos b.start ∈ box M (f.pos i) := by
  have via (r : ℕ) (h : r < b.len) : f.prefixPath b.start r ∈ box r (f.pos b.start) := by
    induction r with
    | zero => rw [prefix_start]; exact box_refl _ _
    | succ r ih =>
      exact box_add (ih (by omega)) (adj_box (f.mem_opps.mp ((b.walk f).alternating r h)).1)
  have length := b.two
  have bound : b.len ≤ M := b.bound
  have endNear : f.pos b.finish ∈ box (b.len-1) (f.pos b.start) := via _ (by omega)
  have adj := f.adj_of_along (Finset.mem_filter.mp attach).2
  exact box_mono (box_add (adj_box adj) (box_symm endNear)) (by omega)

theorem Panel.gate_of_near (a : f.Panel N) {z : ℤ}
    (out : a.origin ∉ f.stripZone (S.image f.pos) R T) (room : 2*M+4 ≤ N)
    (peak : a.Peak z) (near : f.pos i ∈ box M a.origin)
    (site : ∃ j, f.pos i = a.outer z j) :
    ∃ g : f.Gate S R T N i, g.face = a ∧ g.z = z := by
  obtain ⟨j,e⟩ := site
  have h := dot_box near a.frame.axis
  have s := dot_box near a.frame.up
  have t := dot_box near a.frame.down
  have coords := a.frame.grid_proj a.origin z j (a.height z+1)
  rw [e,a.outer_grid] at h s t
  simp only [dot_sub] at coords
  exact ⟨⟨a,z,j,peak,by omega,by omega,e,out⟩,rfl,rfl⟩

end FccHP.Fold
