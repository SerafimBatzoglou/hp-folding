module

public import CubicHP.SlotProjection

/-! Lift a cut of the requested size back to the permutation graph.
    The section provides a lower bound on both sides. -/
@[expose] public section
namespace CubicHP.Mix

open Expansion
variable {n d N : ℕ} (up : N ≤ d*n) (S : Finset (Fin n))

def lifts := Finset.univ.filter (fun j : Fin N => reduce up j ∈ S)

theorem two_sides (lo : n ≤ N) (small : 2*S.card ≤ n) :
    S.card ≤ (lifts up S).card ∧ S.card+(lifts up S).card ≤ Fintype.card (Fin N) := by
  constructor
  · apply Finset.card_le_card_of_injOn (Fin.castLE lo) _ (Fin.castLE_injective lo).injOn
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [section_reduce]⟩
  · have a : Sᶜ.card ≤ (lifts up S)ᶜ.card := by
      apply Finset.card_le_card_of_injOn (Fin.castLE lo) _ (Fin.castLE_injective lo).injOn
      intro i hi
      exact Finset.mem_compl.mpr (fun m => Finset.mem_compl.mp hi
        (by simpa only [section_reduce] using (Finset.mem_filter.mp m).2))
    rw [Finset.card_compl,Finset.card_compl,Fintype.card_fin] at a
    have := Finset.card_le_univ (lifts up S)
    omega

variable (G : Moves (Fin N) (Fin d))

theorem cross_injection (f : Steps (d*d))
    (eq : ∀ p, f n p = (redirect up G p).1) :
    (exits G (lifts up S)).card ≤ (crossing f S).card := by
  apply Finset.card_le_card_of_injOn (port up) _ (port_inj up).injOn
  intro p hp
  have m := (Finset.mem_filter.mp hp).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rw [eq,redirects,slot_first,slot_first]
  exact ⟨(Finset.mem_filter.mp m.1).2,fun t => m.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩)⟩

theorem projected (f : Steps (d*d)) (eq : ∀ p, f n p = (redirect up G p).1)
    (bound : Shrinks G (1/16)) (big : 5 ≤ d) (lo : n ≤ N) (pos : 0 < n)
    (small : 2*S.card ≤ n) : S.card ≤ (crossing f S).card := by
  have : NeZero N := ⟨(pos.trans_le lo).ne'⟩
  have : NeZero d := ⟨by omega⟩
  have h := two_sides up S lo small
  exact (expansion G _ bound (by simpa) h.1 h.2).trans (cross_injection up S G f eq)

end CubicHP.Mix
