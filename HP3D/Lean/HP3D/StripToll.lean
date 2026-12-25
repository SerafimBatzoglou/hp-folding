module

public import HP3D.StripSettle

/-! Interface to the motion table. Keep the ordinary bridge payment or replace it by links from a single restored endpoint to actual retained donors. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

namespace Joint
open Bend
variable {w : Gaps} {i j z : ℤ} {A B D : Finset Site} {n r : ℕ}

theorem of_path (h : allowed i j) (d : D ⊆ donors (z-1) 2 (A∪B))
    (p : Built w (room i j (z-1)) (pt i 0 (z-1)) (pt j 0 (z-1+1)) 134 ∅ D n)
    (e : r ≤ 2*(links A B+n)) : Joint w i j z A B r := by
  rw [seam_eq,sub_add_cancel] at p
  exact ⟨h,n,e,p.mono (Set.Subset.refl _) le_rfl (Subset.refl _) d le_rfl⟩

theorem basic (h : allowed i j) (a : 0 < w.length) (b : i<j → 2 ≤ Lower.span w)
    (u : i=3 → site (pt i 0 (z-1)) ∈ A) (v : j=3 → site (pt j 0 z) ∈ B) :
    Joint w i j z A B (2*(links A B+due w)) := by
  apply of_path h _ (ordinary h (z-1) a b) le_rfl
  rw [sub_add_cancel]
  intro x e
  unfold allowed at h
  rcases mem_insert.mp e with rfl|e
  · by_cases q : i=3
    · exact mem_union_left _ (mem_union_left _ (u q))
    exact mem_union_right _ ((pad_mem (z:=z-1) (n:=2)).mpr (by simp; omega))
  rw [mem_singleton.mp e]
  by_cases q : j=3
  · exact mem_union_left _ (mem_union_right _ (v q))
  exact mem_union_right _ ((pad_mem (z:=z-1) (n:=2)).mpr (by simp; omega))

theorem takeFirst (h : allowed i j) (d : D ⊆ donors (z-1) 2 (A∪B))
    (e : r ≤ 2*(links A B + links {site (firstAt i j (z-1) n)} D)) :
    Joint [0,n] i j z A B r :=
  of_path h d (Bend.first h _ _ _) e

theorem takeLast (h : allowed i j) (d : D ⊆ donors (z-1) 2 (A∪B))
    (e : r ≤ 2*(links A B + links {site (lastAt i j (z-1) n)} D)) :
    Joint [n,0] i j z A B r :=
  of_path h d (lastPay h _ _ _) e

end Joint
end

end HP3D.Profile.Runs.Strip
