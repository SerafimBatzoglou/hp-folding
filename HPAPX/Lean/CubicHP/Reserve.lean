module

public import CubicHP.ParkIdle

/-! Every AC index reserves a tile and three extra even rails well
    beyond the patch. A matched index uses no extra rail. -/
@[expose] public section
namespace CubicHP.Build
variable {g : ℕ}

def beyond (e : Fin g) (k : Fin 3) : Rail :=
  (10*((g : ℤ)+1) + 6*e.val + 2*k.val,2)

def outside (e : Fin g) := Set.range (beyond e)
def region (e : Fin g) := {a | a ∈ tile (base e)} ∪ outside e

theorem beyond_color (e : Fin g) (k : Fin 3) : Color (beyond e k) false := by
  simp only [Color,beyond,Bool.toNat_false]
  omega

theorem beyond_bound (e : Fin g) (k : Fin 3) : Bound g (beyond e k) := by
  simp only [Bound,beyond]
  omega

theorem beyond_unique {e f : Fin g} {i j : Fin 3} (h : beyond e i = beyond f j) :
    e = f ∧ i = j := by
  simp only [beyond,Prod.mk.injEq] at h
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

theorem far (e f : Fin g) :
    Disjoint {a | a ∈ tile (base e)} (outside f) := by
  apply Set.disjoint_left.mpr
  rintro _ m ⟨j,rfl⟩
  obtain ⟨i,k⟩ := in_square.mp (address_mem e)
  have := tile_box i k m
  have := Nat.sqrt_le_self g
  simp only [side,beyond] at *
  omega

theorem regions {e f : Fin g} (ne : e ≠ f) : Disjoint (region e) (region f) := by
  apply Set.disjoint_left.mpr
  rintro a (m|m) (t|t)
  · exact Set.disjoint_left.mp (base_disjoint ne) m t
  · exact Set.disjoint_left.mp (far e f) m t
  · exact Set.disjoint_left.mp (far f e) t m
  · obtain ⟨i,rfl⟩ := m
    obtain ⟨j,eq⟩ := t
    exact ne (beyond_unique eq.symm).1

end CubicHP.Build
