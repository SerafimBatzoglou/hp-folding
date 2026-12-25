module

public import FccHP.Plane

/-! Nearby flat interfaces have parallel planes. The plane through an
interior H adjacent to a boundary consists entirely of interior H sites. -/
@[expose] public section
namespace FccHP

variable {x y z m n : Site} {R : ℕ}

theorem tilt_cross (a : n ∈ tilts) (b : m ∈ tilts) (ne : m ≠ n) (ne' : m ≠ -n) :
    ∃ p ∈ dirs, dot p n = 0 ∧ dot p m = 2 := by
  have test : ∀ i ∈ tilts, ∀ j ∈ tilts, j ≠ i → j ≠ -i →
      ∃ d ∈ dirs, dot d i = 0 ∧ dot d j = 2 := by decide +kernel
  exact test _ a _ b ne ne'

theorem tilt_distance (b : m ∈ tilts) (lx : OnFCC x) (ly : OnFCC y)
    (h : y ∈ box R x) :
    ∃ i : ℤ, Small (2*R) i ∧ dot y m = dot x m + i*2 := by
  refine ⟨(dot y m-dot x m)/2,?_⟩
  simp only [box,band,Finset.mem_product,Finset.mem_Icc] at h
  unfold OnFCC at lx ly
  simp only [tilts,Finset.mem_insert,Finset.mem_singleton] at b
  rcases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Small,dot] <;> omega

theorem plane_cross (a : n ∈ tilts) (b : m ∈ tilts) (ne : m ≠ n) (ne' : m ≠ -n)
    (lx : OnFCC x) (ly : OnFCC y) (near : y ∈ box R x) :
    ∃ t ∈ box (2*R) x, dot x n = dot t n ∧ dot y m = dot t m := by
  obtain ⟨p,l,u,v⟩ := tilt_cross a b ne ne'
  obtain ⟨i,h,e⟩ := tilt_distance b lx ly near
  refine ⟨_,zalong l x h,?_,?_⟩
  · rw [dot_add,dot_zscale,u,Int.mul_zero,add_zero]
  · rw [dot_add,dot_zscale,v,e]

namespace Fold
variable {w : Word} {f : Fold w}

theorem Flat.parallel (a : f.Flat n x) (b : f.Flat m y) (lx : OnFCC x) (ly : OnFCC y)
    (c : f.Clean (7*R+4) x) (h : f.NoBend (7*R+2) x) (near : y ∈ box R x) :
    m = n ∨ m = -n := by
  by_contra! k
  obtain ⟨t,l,u,v⟩ := plane_cross a.1 b.1 k.1 k.2 lx ly near
  have right : t ∈ box (3*R) y := box_mono (box_add (box_symm near) l) (by omega)
  have left := (a.plane (c.shrink (by omega)) (fun _ j => h _ (box_mono j (by omega))) l u).2
  have top := (b.plane (c.shift near) (h.shift near) right v).2
  obtain ⟨p,i,j,s⟩ := tilt_cross a.1 b.1 k.1 k.2
  have o : t+p ∈ f.opps t := by
    rw [top.2,face_mem,add_sub_cancel_left]; exact ⟨adj_add i _,s⟩
  rw [left.2,face_mem,add_sub_cancel_left,j] at o
  omega

def Interior (f : Fold w) (x : Site) := x ∈ f.black ∧ f.opps x = ∅

theorem Flat.nonempty (a : f.Flat n x) : (f.opps x).Nonempty :=
  Finset.card_pos.mp (by rw [a.2,face_card a.1]; decide)

theorem Interior.below (a : f.Interior x) (b : f.Flat n y) (e : Adj y x)
    (c : f.Clean 6 y) (h : f.NoBend 4 y) : dot x n = dot y n - 2 := by
  have k := tilt_levels b.1 e
  rw [dot_sub] at k
  rcases k with k|k|k
  · omega
  · have l := (b.plane (R := 1) c h (adj_box e) (by omega)).2.nonempty
    rw [a.2] at l
    exact (Finset.not_nonempty_empty l).elim
  · have o : x ∈ f.opps y := by
      rw [b.2,face_mem,dot_sub]; exact ⟨e,k⟩
    have r := f.opps_symm o
    rw [a.2] at r
    exact (Finset.notMem_empty _ r).elim

theorem Interior.plane (a : f.Interior x) (b : f.Flat n y) (e : Adj y x)
    (c : f.Clean (7*(R+1)+4) y) (h : f.NoBend (7*(R+1)+2) y)
    (near : z ∈ box R x) (level : dot x n = dot z n) : f.Interior z := by
  let t := z-x+y
  have m : t ∈ box R y := by
    simp only [box,band,Finset.mem_product,Finset.mem_Icc,t,Prod.fst_add,Prod.snd_add,
      Prod.fst_sub,Prod.snd_sub] at near ⊢
    omega
  have i : dot y n = dot t n := by unfold t; rw [dot_add,dot_sub,level,sub_self,zero_add]
  have l := b.plane (c.shrink (by omega)) (fun _ j => h _ (box_mono j (by omega))) m i
  have tz : Adj t z := by rw [Adj,show z-t = x-y by unfold t; abel]; exact e
  have by' : y ∈ f.black := by
    by_contra r
    have k : y ∈ f.opps x := f.mem_opps.mpr ⟨adj_symm e,fun j => r (j.mp a.1)⟩
    rw [a.2] at k
    exact Finset.notMem_empty _ k
  have bz : z ∈ f.black := by
    by_contra r
    have k : z ∈ f.opps t := f.mem_opps.mpr ⟨tz,fun j => r (j.mp (l.1.mp by'))⟩
    rw [l.2.2,face_mem,dot_sub] at k
    have j := a.below b e (c.shrink (by omega)) (fun _ j => h _ (box_mono j (by omega)))
    omega
  refine ⟨bz,?_⟩
  by_contra non
  have o := Finset.nonempty_iff_ne_empty.mpr non
  have yz : z ∈ box (R+1) y := box_mono (box_add (adj_box e) near) (by omega)
  obtain ⟨p,g⟩ := (c.shift (s := 2) yz).clear.flat o bz (h _ (box_mono yz (by omega)))
  have par := b.parallel g (lattice_black by') (lattice_black bz) c h yz
  have eq : dot z p = dot x p := by
    rcases par with rfl|rfl
    · exact level.symm
    · rw [dot_comm,dot_comm x,dot_neg,dot_neg,dot_comm n z,dot_comm n x,level]
  have r := (g.plane (c.shift yz) (h.shift yz) (box_symm near) eq).2.nonempty
  rw [a.2] at r
  exact Finset.not_nonempty_empty r

end Fold
end FccHP
