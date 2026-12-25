module

public import SquareHP.Scan

/-! Count the contour edges and vacant faces on each row and column.
    False indexes columns, true indexes rows. -/
@[expose] public section
namespace SquareHP.Scan
open Flux

def point (b : Bool) (i t : ℤ) : Site := if b then (t,i) else (i,t)
def proj (b : Bool) (x : Site) := if b then x.2 else x.1
def lo (D : Box) (b : Bool) := if b then D.y0 else D.x0
def hi (D : Box) (b : Bool) := if b then D.y1 else D.x1
def levels (D : Box) (b : Bool) := Finset.Ico (lo D b) (hi D b)
def side (E : Finset Seam) (b : Bool) := E.filter fun e => e.1 = b
def edges (E : Finset Seam) (b : Bool) (i : ℤ) :=
  ((side E b).filter (fun e => proj b e.2 = i)).image (fun e => proj (!b) e.2)
def emptyFaces (F : Site → ℤ) (D : Box) := D.faces.filter fun z => F z = 0
def holes (F : Site → ℤ) (D : Box) (b : Bool) (i : ℤ) :=
  ((emptyFaces F D).filter (fun x => proj b x = i)).image (proj (!b))

theorem edge_iff {E : Finset Seam} {b : Bool} {i t : ℤ} :
    t ∈ edges E b i ↔ (b,point b i t) ∈ E := by
  constructor
  · intro h
    obtain ⟨⟨u,x,y⟩,m,e⟩ := Finset.mem_image.mp h
    obtain ⟨s,r⟩ := Finset.mem_filter.mp m
    obtain ⟨k,v⟩ := Finset.mem_filter.mp s
    cases b <;> simp [proj,point] at e r v ⊢ <;> subst_vars <;> exact k
  · intro h
    exact Finset.mem_image.mpr ⟨(b,point b i t),Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨h,rfl⟩,by cases b <;> rfl⟩,by cases b <;> rfl⟩

theorem point_mem {D : Box} {b : Bool} {i t : ℤ} :
    point b i t ∈ D.faces ↔ i ∈ levels D b ∧ lo D (!b) ≤ t ∧ t < hi D (!b) := by
  cases b <;> simp [point,Box.faces,levels,lo,hi,and_assoc,and_left_comm,and_comm]

theorem fibre_le {α : Type} (S : Finset α) (T : Finset ℤ) (a b : α → ℤ) :
    (∑ i ∈ T, (((S.filter (fun x => a x = i)).image b).card : ℤ)) ≤ S.card := by
  have small : (∑ i ∈ T, ((S.filter (fun x => a x = i)).image b).card) ≤
      ∑ i ∈ T, (S.filter (fun x => a x = i)).card :=
    Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
  rw [Finset.sum_card_fiberwise_eq_card_filter] at small
  simpa only [Nat.cast_sum] using Int.ofNat_le.mpr (small.trans (Finset.card_filter_le _ _))

theorem partition (E : Finset Seam) :
    (side E false).card + (side E true).card = E.card := by
  have eq : side E true = E.filter (fun e => ¬e.1 = false) := by
    ext e
    cases h : e.1 <;> simp [side,h]
  rw [eq,side]
  exact Finset.card_filter_add_card_filter_not _

def Across (F : Site → ℤ) (E : Finset Seam) (D : Box) : Prop :=
  (∀ x, F x ≠ 0 → x ∈ D.faces) ∧
  (∀ x y, Adj x y → jump F x y ≠ 0 → seam x y ∈ E)

namespace Across
variable {F : Site → ℤ} {E : Finset Seam} {D : Box} (A : Across F E D)
include A

theorem scan {b : Bool} {i : ℤ} (m : i ∈ levels D b) :
    Line (fun t => F (point b i t)) (edges E b i) (holes F D b i)
      (lo D (!b)) (hi D (!b)) := by
  constructor
  · exact fun t n => (point_mem.mp (A.1 _ n)).2
  · intro t u v z
    exact Finset.mem_image.mpr ⟨point b i t,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨point_mem.mpr ⟨m,u,v⟩,z⟩,by cases b <;> rfl⟩,by cases b <;> rfl⟩
  · intro t ne
    rw [edge_iff]
    cases b
    · have a : Adj (i,t) (i+1,t) := by simp [Adj,dirs,Prod.mk_sub_mk]
      have n : jump F (i,t) (i+1,t) ≠ 0 := by
        simpa [jump,left,south,sub_eq_zero] using (show F (i,t) ≠ F (i,t-1) from Ne.symm ne)
      simpa [seam,point] using A.2 _ _ a n
    · have a : Adj (t,i) (t,i+1) := by simp [Adj,dirs,Prod.mk_sub_mk]
      have n : jump F (t,i) (t,i+1) ≠ 0 := by
        simpa [jump,left,west,sub_eq_zero] using (show F (t-1,i) ≠ F (t,i) from ne)
      simpa [seam,point] using A.2 _ _ a n

end Across
end SquareHP.Scan
