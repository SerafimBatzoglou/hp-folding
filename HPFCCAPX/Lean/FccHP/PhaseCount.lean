module

public import FccHP.PhasePacking

/-! Compare the best packing to the average using exact integer
counts. This also handles zero edges and zero phases. -/
@[expose] public section
namespace FccHP
open Seven
variable {g p bits : ℕ} {V : Type}
namespace Tripartite
variable {G : Tripartite V g} {i j l r u v : Inner g p}
  {x y a b e : Fin g} {t : Fin p}
  {c : Inner g p → Option (Side g p × Side g p)}

variable [DecidableEq V]

theorem phase_sum (G : Tripartite V g) (c : Inner g p → Option (Side g p × Side g p)) :
    (Finset.univ.filter (fun i : Inner g p =>
      (Thin.prune (G.verified c) i).isSome)).card = ∑ t : Fin p, (G.phase c t).size := by
  rw [Finset.card_filter,← Finset.univ_product_univ,Finset.sum_product_right]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Selection.size,Finset.card_filter,phase,Option.isSome_map]

theorem missing {bad : Finset (Inner g p)}
    (kept : ∀ i, i ∉ bad → ∃ l r, Thin.prune (G.verified c) i = some (l,r)) :
    (g-(G.best c).size)*p ≤ bad.card := by
  let good := Finset.univ.filter (fun i : Inner g p => (Thin.prune (G.verified c) i).isSome)
  have sub : Finset.univ \ bad ⊆ good := by
    intro i hi
    obtain ⟨l,r,eq⟩ := kept i (Finset.mem_sdiff.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [eq]; rfl⟩
  have le : good.card ≤ (G.best c).size*p := by
    have b := Finset.sum_le_sum (s := Finset.univ) (fun t _ => G.best_ge c t)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] at b
    exact (phase_sum G c).le.trans b
  have total := (Finset.card_le_card sub).trans le
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin] at total
  rw [Nat.sub_mul]
  omega

theorem loss {B : Finset (Inner g p)}
    (present : ∀ i, i ∉ B → ∃ l r, G.verified c i = some (l,r))
    (sep : ∀ i j, i ∉ B → j ∉ B → i ≠ j → ∀ l r l' r',
      c i = some (l,r) → c j = some (l',r') → l ≠ l' ∧ r ≠ r') :
    (g-(G.best c).size)*p ≤ 3*B.card := by
  have clean : ∀ i j, i ∉ B → j ∉ B → i ≠ j → ∀ l r l' r',
      G.verified c i = some (l,r) → G.verified c j = some (l',r') → l ≠ l' ∧ r ≠ r' := by
    intro i j m n ne l r l' r' h k
    have diff := sep i j m n ne _ _ _ _ (verified_iff.mp h).1 (verified_iff.mp k).1
    exact ⟨fun e => diff.1 (congrArg abKey e),fun e => diff.2 (congrArg bcKey e)⟩
  obtain ⟨bad,bound,kept⟩ := Thin.loss present clean
  exact (missing kept).trans bound

end Tripartite
end FccHP
