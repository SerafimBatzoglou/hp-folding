module

public import CubicHP.Margin

/-! Place the tiles in row order. For an incomplete packing treat all
    rails of every unmatched tile as unreliable in the score estimate. -/
@[expose] public section
namespace CubicHP.Build

def side (g : ℕ) := g.sqrt + 1
def address {g : ℕ} (e : Fin g) : Index := (e.val / side g + 1,e.val % side g + 1)

variable {g : ℕ}

theorem address_mem (e : Fin g) : address e ∈ square (side g) := by
  have pos : 0 < side g := Nat.succ_pos _
  have small : e.val < side g * side g := e.isLt.trans (Nat.lt_succ_sqrt g)
  exact in_square.mpr ⟨⟨Nat.succ_le_succ (Nat.zero_le _),(Nat.div_lt_iff_lt_mul pos).mpr small⟩,
    ⟨Nat.succ_le_succ (Nat.zero_le _),Nat.mod_lt e.val pos⟩⟩

theorem address_inj : Function.Injective (address (g := g)) := by
  intro e f eq
  obtain ⟨u,v⟩ := Prod.mk.inj eq
  have a := Nat.mod_add_div e.val (side g)
  rw [Nat.succ.inj u,Nat.succ.inj v,Nat.mod_add_div] at a
  exact Fin.ext a.symm

theorem side_extra (h : 0 < g) (a : ℕ) :
    (side g+2)*(side g+2) - a ≤ g-a + 15*g.sqrt := by
  have := Nat.sqrt_pos.mpr h
  have := Nat.sqrt_le g
  unfold side
  rw [show g.sqrt+1+2 = g.sqrt+3 by omega,Nat.add_mul,Nat.mul_add,Nat.mul_add]
  omega

theorem patch_rim (s : Finset (Fin g)) :
    (rim (side g) (s.image address)).card ≤ (g-s.card + 15*g.sqrt)*32 := by
  by_cases h : 0 < g
  · have sub : s.image address ⊆ square (side g) :=
      Finset.image_subset_iff.mpr fun i _ => address_mem i
    refine (rim_bound sub).trans (Nat.mul_le_mul_right 32 ?_)
    rw [Finset.card_image_of_injective _ address_inj]
    exact side_extra h s.card
  · have z : s = ∅ := Finset.eq_empty_of_forall_notMem (fun i _ => h (Nat.zero_lt_of_lt i.isLt))
    rw [z,Finset.image_empty,rim]
    have e : lanes (side g) ∅ = ∅ := by simp [lanes]
    rw [e,Finset.filter_empty,Finset.card_empty]
    exact Nat.zero_le _

end CubicHP.Build
