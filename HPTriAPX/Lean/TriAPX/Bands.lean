module
public import TriAPX.SideChart

/-! The twelve bands have depth d. Their active supporting coordinate
is strictly greater than every other signed coordinate. -/
@[expose] public section
namespace TriAPX.Stops
open Finset Projection
variable {C : Circuit} {E R d w : ℤ} (W : Stops C R d)

noncomputable def ceiling (i : Ray) := W.support i - proj (axis (W.faceDir i)) (C.center R)

/-- The second argument of a column site is its drop from the maximum. -/
noncomputable def cell (i : Ray) (x k : ℤ) := W.grid i x (W.ceiling i-k)

noncomputable def band (w : ℤ) (p : Ray × Bool) : Finset Site :=
  ((columns R w p.2) ×ˢ Icc 0 d).image fun a => W.cell p.1 a.1 a.2

theorem mem_band {p : Ray × Bool} {z : Site} :
    z ∈ W.band w p ↔ ∃ x ∈ columns R w p.2, ∃ k : ℤ, 0 ≤ k ∧ k ≤ d ∧ W.cell p.1 x k = z := by
  constructor
  · intro h
    obtain ⟨⟨x,k⟩,a,b⟩ := mem_image.mp h
    obtain ⟨l,r⟩ := mem_product.mp a
    exact ⟨x,l,k,(mem_Icc.mp r).1,(mem_Icc.mp r).2,b⟩
  rintro ⟨x,l,k,lo,hi,rfl⟩
  exact mem_image.mpr ⟨(x,k),mem_product.mpr ⟨l,mem_Icc.mpr ⟨lo,hi⟩⟩,rfl⟩

theorem depth_row (i : Ray) (z : Site) : W.depth i z = W.ceiling i - W.row i z := by
  rw [depth,ceiling,row,proj_sub]
  omega

variable (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
include s per

theorem cell_coords (i : Ray) (x k : ℤ) :
    W.depth i (W.cell i x k) = k ∧ W.col i (W.cell i x k) = x := by
  rw [W.depth_row,cell]
  obtain ⟨a,b⟩ := W.grid_coords s per i x (W.ceiling i-k)
  rw [a,b]
  omega

theorem distinct_cells (i : Ray) :
    Function.Injective (fun a : ℤ × ℤ => W.cell i a.1 a.2) := by
  rintro ⟨x,k⟩ ⟨y,l⟩ h
  change W.cell i x k = W.cell i y l at h
  have a := W.cell_coords s per i x k
  rw [h] at a
  have b := W.cell_coords s per i y l
  exact Prod.ext (a.2.symm.trans b.2) (a.1.symm.trans b.1)

variable (bal : C.box.Balanced R d) (m : Margin R d w)
include bal m

theorem separation {p : Ray × Bool} {z : Site} (hz : z ∈ W.band w p) :
    z ∈ C.box.sites ∧ R-17*d ≤ W.row p.1 z ∧
    ∀ j, j ≠ W.faceDir p.1 → proj (axis j) (z-C.center R) ≤ R-10000*d := by
  obtain ⟨x,hx,k,lo,hi,rfl⟩ := (W.mem_band).mp hz
  have h := m.range hx
  have l : near (W.ceiling p.1) R (16*d) := level bal _
  unfold near at l
  have := m.lower
  have := m.upper
  have := m.pos
  have a := (W.cell_coords s per p.1 x k).1
  have b (j : Ray) (ne : j ≠ W.faceDir p.1) :
      proj (axis j) (W.cell p.1 x k-C.center R) ≤ R-10000*d := by
    unfold cell
    apply (W.grid_other s per ne (by omega) (by omega)).trans
    omega
  refine ⟨Projection.inside (fun j => ?_),?_,b⟩
  · by_cases e : j = W.faceDir p.1
    · rw [e]
      unfold depth support at a
      omega
    have hb := b j e
    have c : near (height C.box j - proj (axis j) (C.center R)) R (16*d) := level bal _
    unfold near at c
    rw [proj_sub] at hb
    omega
  rw [W.depth_row] at a
  omega

theorem bands_disjoint {p q : Ray × Bool} {z : Site}
    (hp : z ∈ W.band w p) (hq : z ∈ W.band w q) : p = q := by
  have a := W.separation s per bal m hp
  have b := W.separation s per bal m hq
  have eq : p.1 = q.1 := by
    apply W.face_inj s per
    by_contra ne
    have l := b.2.2 _ ne
    have u := a.2.1
    unfold row at u
    have := m.pos
    omega
  refine Prod.ext eq (m.exclusive (x := W.col p.1 z) ?_ ?_)
  · obtain ⟨x,hx,k,_,_,rfl⟩ := W.mem_band.mp hp
    rw [(W.cell_coords s per _ _ _).2]
    exact hx
  obtain ⟨x,hx,k,_,_,rfl⟩ := W.mem_band.mp hq
  rw [eq,(W.cell_coords s per _ _ _).2]
  exact hx

end TriAPX.Stops
