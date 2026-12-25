module

public import CubicHP.Reference

/-! Transfer the two-box site estimate to packet losses at actual
    return middles and charge up to four end packets per strand. -/
@[expose] public section
namespace CubicHP

def pairs (g M : ℕ) : Finset (Fin g × Fin M) := Finset.univ ×ˢ Finset.univ

theorem mem_pairs {g M : ℕ} (p : Fin g × Fin M) : p ∈ pairs g M := by simp [pairs]

theorem pairs_card (g M : ℕ) : (pairs g M).card = g*M := by simp [pairs]

def interior {M : ℕ} (p : Fin M) := 2 ≤ p.val ∧ p.val+2 < M

def ends (M : ℕ) := Finset.univ.filter (fun i : Fin M => i.val < 2 ∨ M ≤ i.val+2)

theorem ends_bound (M : ℕ) : (ends M).card ≤ 4 := by
  let code (i : Fin M) := if i.val < 2 then i.val else 2+(M-1-i.val)
  refine Finset.card_range 4 ▸ ?_
  apply Finset.card_le_card_of_injOn code
  · intro i hi
    have := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_coe,Finset.mem_range]
    unfold code
    split <;> omega
  · intro i hi j hj eq
    have := (Finset.mem_filter.mp hi).2
    have := (Finset.mem_filter.mp hj).2
    unfold code at eq
    apply Fin.ext
    split_ifs at eq <;> omega

namespace Graph
open Spell
variable {g M w : ℕ} (G : Graph g) (name : Vertex → Name M w) (f : Fold (G.word name))

def Survives (p : Fin g × Fin M) :=
  interior p.2 ∧ ∃ j, G.Reference name p j ∧ Clear f (100000*K w) (f.pos j)

theorem survival (pos : 0 < w) :
    ∃ bad : Finset (Fin g × Fin M), bad.card ≤ 10^37 * (K w)^6 * (f.deficit+g) ∧
      ∀ p, p ∉ bad → G.Survives name f p := by
  let ref (p : Fin g × Fin M) := (G.reference_exists name pos p).choose
  have r (p) : G.Reference name p (ref p) := (G.reference_exists name pos p).choose_spec
  let near := (pairs g M).filter fun p => f.pos (ref p) ∈ marked f (100000*K w)
  let endPackets := (Finset.univ : Finset (Fin g)) ×ˢ ends M
  have markedCount : near.card ≤ (marked f (100000*K w)).card :=
    Finset.card_le_card_of_injOn (fun p => f.pos (ref p))
      (fun _ h => (Finset.mem_filter.mp h).2) (by
        intro p _ q _ eq
        have same : ref p = ref q := f.unique eq
        exact (r p).unique (same.symm ▸ r q))
  have endCount : endPackets.card ≤ 4*g := by
    rw [show endPackets = _ from rfl,Finset.card_product,Finset.card_fin,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (ends_bound M)
  refine ⟨near ∪ endPackets,(Finset.card_union_le ..).trans
    ((Nat.add_le_add markedCount endCount).trans (G.two_box_cost name pos f)),?_⟩
  intro p out
  rw [Finset.mem_union] at out
  refine ⟨?_,ref p,r p,clear_away fun h => out (.inl (Finset.mem_filter.mpr ⟨mem_pairs _,h⟩))⟩
  have miss : p.2 ∉ ends M :=
    fun h => out (.inr (Finset.mem_product.mpr ⟨Finset.mem_univ _,h⟩))
  simp only [ends,Finset.mem_filter,Finset.mem_univ,true_and] at miss
  unfold interior
  omega

end Graph
end CubicHP
