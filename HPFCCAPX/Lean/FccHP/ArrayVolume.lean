module

public import FccHP.ArrayPlan

/-! Lower bound on the number of present keys using only full
tiles. Unmatched idle lanes can only improve the lower bound. -/
@[expose] public section
namespace FccHP.Stack
open Route Seven Alphabet
variable {bits n p g d : ℕ} {pos : 0 < bits} {u v : ℤ}
  {V : Type} {G : Tripartite V g} {c : Selection g} {F : Family bits p g}
  {L R : Equiv.Perm (Fin g)} {i : Fin g} {a : Fin 3} {b : Fin 7}
variable {D : Fin (10*g) → Keys} {J : Keys} {k : Grid.Key}

def padded (N d : ℕ) : Keys :=
  Finset.Icc (-1 : ℤ) N ×ˢ Finset.Icc (-1 : ℤ) d ×ˢ Finset.Icc (-1 : ℤ) (7*(d:ℤ))

theorem padded_card (N d : ℕ) :
    (padded N d).card = (N+2)*((d+2)*(7*d+2)) := by
  simp only [padded,Finset.card_product,Int.card_Icc]
  congr 1


def InBox (N d : ℕ) (J : Keys) := ∀ k ∈ J,
  0 ≤ k.1 ∧ k.1 < N ∧ 0 ≤ k.2.1 ∧ k.2.1 < d ∧ 0 ≤ k.2.2 ∧ k.2.2 < 7*(d:ℤ)

def keyAt (x : Fin g × ℕ × Fin 7) : Grid.Key :=
  (x.2.1,row x.1,baseZ x.1 + x.2.2.val)

theorem key_cell {x : Fin g × ℕ × Fin 7} (lt : x.2.1 < 2*n) :
    Cell n (row x.1) (baseZ x.1) (keyAt x) := by
  have := x.2.2.isLt
  simp [Cell,keyAt]
  omega

namespace Arrayed
variable (h : Arrayed pos F c L R D)
include h

theorem box : InBox (period bits*p) (side g) (Finset.univ.biUnion D) := by
  intro k m
  obtain ⟨t,_,w⟩ := Finset.mem_biUnion.mp m
  obtain ⟨⟨i,s⟩,rfl⟩ := (permute L R).2 t
  have l := (h i).inside s k w
  have := loc_bounds i
  have := origin_eq bits p
  unfold Cell at l
  omega

theorem volume : c.size * ((period bits*p)*7) ≤ (Finset.univ.biUnion D).card := by
  let A := (Finset.univ.filter fun i => (c i).isSome) ×ˢ
    Finset.range (2*origin bits p) ×ˢ (Finset.univ : Finset (Fin 7))
  have eq : A.card = c.size * ((period bits*p)*7) := by
    simp only [A,Finset.card_product,Finset.card_range,Finset.card_univ,Fintype.card_fin,
      Selection.size,origin_eq]
  rw [← eq]
  have loc (x : Fin g × ℕ × Fin 7) (m : x ∈ A) :
      (c x.1).isSome ∧ Cell (origin bits p) (row x.1) (baseZ x.1) (keyAt x) := by
    obtain ⟨e,n⟩ := Finset.mem_product.mp m
    exact ⟨(Finset.mem_filter.mp e).2,key_cell (Finset.mem_range.mp (Finset.mem_product.mp n).1)⟩
  refine Finset.card_le_card_of_injOn keyAt ?_ ?_
  · intro x m
    obtain ⟨e,l⟩ := loc x m
    obtain ⟨s,w⟩ := (h x.1).full e _ l
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,w⟩
  · rintro ⟨i,t,a⟩ m ⟨j,r,b⟩ e eq
    have h₁ := (loc _ m).2
    have h₂ := (loc _ e).2
    rw [eq] at h₁
    have ij : i = j := loc_unique h₁ h₂
    subst j
    simp [keyAt,Fin.ext_iff] at eq ⊢
    exact eq

end Arrayed
end FccHP.Stack
