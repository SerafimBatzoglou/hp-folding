module

public import SquareHP.RimDegree

/-! The jumps of a potential cannot end at a vertex. On this connected
    degree-two boundary a nontrivial supported jump must use every edge. -/
@[expose] public section
namespace SquareHP.Flux

theorem sum_outgoing (F : Site → ℤ) (x : Site) :
    ∑ d ∈ dirs, jump F x (x+d) = 0 := by
  have p : (1,0) ∉ ({(-1,0),(0,1),(0,-1)} : Finset Site) := by decide
  have q : (-1,0) ∉ ({(0,1),(0,-1)} : Finset Site) := by decide
  have r : (0,1) ∉ ({(0,-1)} : Finset Site) := by decide
  rw [dirs,Finset.sum_insert p,Finset.sum_insert q,Finset.sum_insert r,Finset.sum_singleton]
  obtain ⟨i,j⟩ := x
  simp [jump,left,west,south,Prod.mk_add_mk,show ¬ i < i+ -1 by omega,show ¬ j < j+ -1 by omega]
  rw [show i+ -1 = i-1 by omega,show j+ -1 = j-1 by omega]
  omega

theorem no_leaf {F : Site → ℤ} {x p : Site}
    (only : ∀ y, Adj x y → jump F x y ≠ 0 → y = p) : Clear F x := by
  intro y a
  by_contra j
  have u := sum_outgoing F x
  have z (d : Site) (b : d ∈ dirs) (ne : d ≠ y-x) : jump F x (x+d) = 0 := by
    by_contra n
    have e := (only (x+d) (adj_add b _) n).trans (only y a j).symm
    exact ne (by rw [← e,add_sub_cancel_left])
  rw [Finset.sum_eq_single_of_mem (y-x) a z,add_sub_cancel] at u
  exact j u

end SquareHP.Flux

namespace SquareHP.Rails.Size.Program.Cell
open Flux
variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word} (C : B.Cell f)
  {F : Site → ℤ} {x y : Site}

theorem on_rim (u : C.Incident x y) : x ∈ C.rim := by
  obtain ⟨r,t,a,b,c,e,n⟩ := C.parameters u
  simp only [rim,Fold.boundary,Finset.mem_union]
  rcases n with ⟨h,_⟩|⟨p,_⟩|⟨q,_⟩
  · rcases h with rfl|rfl
    · exact .inl (.inl (.inl (Finset.mem_image.mpr ⟨t,Finset.mem_Icc.mpr c,e.symm⟩)))
    · exact .inl (.inr (Finset.mem_image.mpr ⟨t,Finset.mem_Icc.mpr
        (by unfold betweenTimes at c; omega),e.symm⟩))
  · rw [p,f.at_index] at e
    exact .inr (Finset.mem_image.mpr ⟨r,Finset.mem_Icc.mpr ⟨a,b⟩,e.symm⟩)
  · rw [q,f.at_index] at e
    exact .inl (.inl (.inr (Finset.mem_image.mpr ⟨r,Finset.mem_Icc.mpr ⟨a,b⟩,e.symm⟩)))

def OnContour (F : Site → ℤ) :=
  ∀ p q, Adj p q → jump F p q ≠ 0 → seam p q ∈ C.contour

theorem quiet (u : C.OnContour F) (e : C.Incident x y) (eq : jump F x y = 0) : Clear F x := by
  obtain ⟨p,h⟩ := (C.rim_degree e).only e
  apply no_leaf (p := p)
  intro z a j
  exact h z ⟨a,u x z a j⟩ (by rintro rfl; exact j eq)

theorem uniform (u : C.OnContour F) : Seam.Stable C.contour (Clear F) := by
  intro p q a m
  exact ⟨fun h => C.quiet u ⟨adj_symm a,by rwa [seam_swap]⟩
    (by rw [jump_symm,h _ a,neg_zero]),fun h => C.quiet u ⟨a,m⟩
    (by rw [jump_symm,h _ (adj_symm a),neg_zero])⟩

theorem all_jumps (u : C.OnContour F) (v : Vanish F) {p : Site} (nz : F p ≠ 0)
    (e : C.Incident x y) : jump F x y ≠ 0 := by
  obtain ⟨r,h⟩ := v.cross_right nz
  have a : Adj (r,p.2) (r,p.2+1) := by simp [Adj,dirs,Prod.mk_sub_mk]
  have q := C.connected (C.uniform u)
  intro eq
  have base := (q x (C.on_rim e)).mp (C.quiet u e eq)
  exact h ((q _ (C.on_rim ⟨a,u _ _ a h⟩)).mpr base _ a)

end SquareHP.Rails.Size.Program.Cell
