module

public import CubicHP.CutCount

/-! Any injective routing of the full port set gives an incidence
    bound twice the number of ports per vertex, even with loops. -/
@[expose] public section
namespace CubicHP.Mix

open Expansion
variable {d n : ℕ} (route : ∀ n, Port n d → Port n d)

def destinations : Steps d := fun n p => (route n p).1

theorem incident_bound (inj : Function.Injective (route n)) (i : Fin n) :
    (around (destinations route) i).card ≤ 2*d := by
  let out := Finset.univ.filter (fun p : Port n d => p.1 = i)
  let ins := Finset.univ.filter (fun p : Port n d => (route n p).1 = i)
  have sub : around (destinations route) i ⊆ out ∪ ins := by
    intro p hp
    apply Finset.mem_union.mpr
    exact (Finset.mem_filter.mp hp).2.imp (fun e => Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
      (fun e => Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
  have o : out.card ≤ d := by
    have a : out.card ≤ (Finset.univ : Finset (Fin d)).card := by
      apply Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _)
      intro p hp q hq eq
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) eq
    simpa using a
  have b : ins.card ≤ out.card := by
    apply Finset.card_le_card_of_injOn (route n) _ inj.injOn
    exact fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le out ins).trans (by omega))

end CubicHP.Mix
