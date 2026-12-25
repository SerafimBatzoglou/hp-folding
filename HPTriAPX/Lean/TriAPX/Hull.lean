module
public import TriAPX.Plateau

/-! The component is the lattice hull cut out by six tight axial
inequalities. Every point touches one of the supporting lines. -/
@[expose] public section
namespace TriAPX
open Finset

def taxi (z : Site) : ℕ := z.1.natAbs + z.2.natAbs

theorem closer (z : Site) (nz : z ≠ 0) :
    ∃ d ∈ dirs, taxi (z-d) < taxi z ∧
      ∀ u ∈ axes, 0 < proj u d → 0 < proj u z := by
  obtain ⟨x,y⟩ := z
  have n : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    exact nz (Prod.ext h.1 h.2)
  by_cases xp : 0 < x
  · by_cases yp : 0 < y
    · refine ⟨(1,1),by decide,?_,?_⟩ <;> simp [taxi,axes,proj] <;> omega
    refine ⟨(1,0),by decide,?_,?_⟩ <;> simp [taxi,axes,proj] <;> omega
  by_cases yp : 0 < y
  · refine ⟨(0,1),by decide,?_,?_⟩ <;> simp [taxi,axes,proj] <;> omega
  by_cases xz : x = 0
  · refine ⟨(0,-1),by decide,?_,?_⟩ <;> simp [taxi,axes,proj] <;> omega
  by_cases yz : y = 0
  · refine ⟨(-1,0),by decide,?_,?_⟩ <;> simp [taxi,axes,proj] <;> omega
  refine ⟨(-1,-1),by decide,?_,?_⟩ <;> simp [taxi,axes,proj] <;> omega

theorem proj_sub (u x y : Site) : proj u (x-y) = proj u x - proj u y := by
  simp only [proj,Prod.fst_sub,Prod.snd_sub,Int.mul_sub]
  omega

variable {X : Finset Site} {x : Site}

theorem Sharp.hull (s : Sharp X) (di : Diamond X) :
    x ∈ X ↔ ∀ u ∈ axes, ∃ z ∈ X, proj u x ≤ proj u z := by
  refine ⟨fun h _ _ => ⟨x,h,le_rfl⟩,?_⟩
  intro h
  obtain ⟨y,hy,best⟩ := exists_min_image X (fun y => taxi (x-y)) s.joined.ne
  by_contra out
  have ne : x-y ≠ 0 := by
    intro e
    exact out ((sub_eq_zero.mp e).symm ▸ hy)
  obtain ⟨d,hd,near,prog⟩ := closer (x-y) ne
  have no : y+d ∉ X := by
    intro yes
    exact (not_le.mpr near) (by simpa only [sub_add_eq_sub_sub] using best _ yes)
  obtain ⟨u,hu,highest,p⟩ := s.expose di hy hd no
  have b := prog u hu p
  rw [proj_sub] at b
  obtain ⟨z,hz,k⟩ := h u hu
  have := highest z hz
  omega

theorem Sharp.boundary (s : Sharp X) (di : Diamond X) (hx : x ∈ X) :
    ∃ u ∈ axes, ∀ z ∈ X, proj u z ≤ proj u x := by
  have small := s.sparse x hx
  obtain ⟨e,he,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (link X x).card < dirs.card by rw [card_dirs]; omega)
  obtain ⟨u,hu,h,_⟩ := s.expose di hx he (fun hv => out (mem_link.mpr ⟨he,hv⟩))
  exact ⟨u,hu,h⟩

end TriAPX
