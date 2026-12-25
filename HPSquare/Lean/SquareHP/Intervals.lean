module

public import SquareHP.Skipped
public import Mathlib.Algebra.BigOperators.Intervals

/-! Cost of column intervals on all five rows. A range of intervals
    controls every row's change of offset within that range. -/
@[expose] public section
namespace SquareHP.Rails

abbrev Grid (n k : ℕ) := Fin 5 → RankList n k

namespace Grid
variable {n k : ℕ} (G : Grid n k)

def cost (i : ℕ) := ∑ r, (G r).skipped i
def charge (U : Finset ℕ) := ∑ i ∈ U, G.cost i

theorem total : G.charge (Finset.range (k-1)) ≤ 5*(n-k) := by
  rw [charge]
  unfold cost
  rw [Finset.sum_comm]
  have h : (∑ r, (G r).spent (k-1)) ≤ ∑ _r : Fin 5, (n-k) :=
    Finset.sum_le_sum fun r _ => (G r).total
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,RankList.spent] using h

theorem disjoint_budget {α : Type} {J : Finset α} {U : α → Finset ℕ}
    (sep : (↑J : Set α).PairwiseDisjoint U)
    (sub : ∀ j ∈ J, U j ⊆ Finset.range (k-1)) :
    (∑ j ∈ J, G.charge (U j)) ≤ 5*(n-k) := by
  have h : J.biUnion U ⊆ Finset.range (k-1) := by
    intro i hi
    obtain ⟨j,hj,v⟩ := Finset.mem_biUnion.mp hi
    exact sub j hj v
  have a : G.charge (J.biUnion U) ≤ G.charge (Finset.range (k-1)) :=
    Finset.sum_le_sum_of_subset h
  unfold charge at *
  rw [Finset.sum_biUnion sep] at a
  exact a.trans G.total

theorem expensive {α : Type} {J : Finset α} {U : α → Finset ℕ} {g : ℕ}
    (sep : (↑J : Set α).PairwiseDisjoint U)
    (sub : ∀ j ∈ J, U j ⊆ Finset.range (k-1))
    (high : ∀ j ∈ J, g ≤ 4*G.charge (U j)) :
    J.card * g ≤ 20*(n-k) := by
  have h := Finset.sum_le_sum high
  rw [Finset.sum_const,smul_eq_mul,← Finset.mul_sum] at h
  have := G.disjoint_budget sep sub
  omega

theorem row_charge (r : Fin 5) {a b : ℕ} (h : a ≤ b) :
    (G r).spent b ≤ (G r).spent a + G.charge (Finset.Ico a b) := by
  have s : (∑ i ∈ Finset.Ico a b, (G r).skipped i) ≤ G.charge (Finset.Ico a b) :=
    Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun j => (G j).skipped i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  have e := Finset.sum_range_add_sum_Ico (G r).skipped h
  unfold RankList.spent
  omega

theorem displacement {r : Fin 5} {a b i j x y : ℕ}
    (u : (G r).Holds i x) (v : (G r).Holds j y)
    (lo : a ≤ i) (mid : i ≤ j) (hi : j < b) :
    let e := G.charge (Finset.Ico a b)
    y + i ≤ x + j + e ∧ x + j ≤ y + i + e := by
  have p := u.offset
  have q := v.offset
  have d := G.row_charge r (show a ≤ b by omega)
  have := (G r).spent_mono lo
  have := (G r).spent_mono mid
  have := (G r).spent_mono (show j+1 ≤ b from hi)
  have := (G r).spent_mono (show i+1 ≤ b by omega)
  dsimp only
  omega

theorem mark_order {r t : Fin 5} {a b i j h x₀ y₀ x y g : ℕ}
    (rx : (G r).Holds h x₀) (ty : (G t).Holds h y₀)
    (u : (G r).Holds i x) (v : (G t).Holds j y)
    (lo : a ≤ h) (mi : h ≤ i) (mj : h ≤ j) (ui : i < b) (uj : j < b)
    (cheap : 2*G.charge (Finset.Ico a b) < g)
    (apart : x + y₀ + g ≤ y + x₀) : i < j := by
  have s := G.displacement rx u lo mi ui
  have d := G.displacement ty v lo mj uj
  dsimp only at s d
  omega

end Grid
end SquareHP.Rails
