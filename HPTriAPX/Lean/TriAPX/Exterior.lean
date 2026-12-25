module
public import TriAPX.Turns
public import Mathlib.Data.Int.Interval

/-! Exterior access certified by the number of available lattice sites. -/
@[expose] public section
namespace TriAPX
open Finset

def square (c : Site) (s : ℕ) : Finset Site :=
  Icc (c.1-s) (c.1+s) ×ˢ Icc (c.2-s) (c.2+s)

theorem square_size (c : Site) (s : ℕ) : (square c s).card = (2*s+1)^2 := by
  rw [square,card_product,Int.card_Icc,Int.card_Icc,pow_two]
  congr 1 <;> omega

namespace Flow
variable {F : Flow} {c : Site} {s : ℕ}

def Confined (F : Flow) (c : Site) (s : ℕ) :=
  ∀ z, z ∉ square c s → F.Clear z

theorem zero_row (F : Flow) (x y : ℤ) (h : ∀ t, F.Clear (t,y)) :
    F.A x y = 0 := by
  by_cases e : F.east ≤ x
  · exact F.right _ _ e
  have a := F.across (x+1) y
  rw [add_sub_cancel_right,zero_row F (x+1) y h,D,N,h _,h _] at a
  omega
termination_by (F.east-x).toNat
decreasing_by omega

theorem Confined.column (b : F.Confined c s) (x y : ℤ)
    (col : ∀ t, F.Clear (x,t)) : F.A x y = 0 := by
  by_cases high : c.2+s < y
  · apply F.zero_row
    intro t
    apply b
    simp [square]
    omega
  have v := F.vertical x (y+1)
  rw [add_sub_cancel_right,B,b.column x (y+1) col,D,E,col _,col _] at v
  omega
termination_by (c.2+s+1-y).toNat
decreasing_by omega

theorem Confined.out (b : F.Confined c s) {z : Site} (h : z ∉ square c s) :
    F.Outside z := by
  intro q
  rw [(b z h).flat q 0,face]
  simp only [square,mem_product,mem_Icc] at h
  by_cases v : c.2-s ≤ z.2 ∧ z.2 ≤ c.2+s
  · apply b.column
    intro t
    apply b
    simp [square]
    omega
  apply F.zero_row
  intro t
  apply b
  simp [square]
  omega

theorem Confined.escape (b : F.Confined c s) {α : Type} (f : α → Site)
    (inj : Function.Injective f) {T : Finset α} (large : (2*s+1)^2 < T.card) :
    ∃ i ∈ T, F.Outside (f i) := by
  by_contra bad
  have sub : T.image f ⊆ square c s := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    by_contra out
    exact bad ⟨i,hi,b.out out⟩
  have := card_le_card sub
  rw [square_size,card_image_of_injective _ inj] at this
  omega

end Flow
end TriAPX
