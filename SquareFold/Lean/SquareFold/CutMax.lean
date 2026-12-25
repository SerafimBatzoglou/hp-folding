module

public import SquareFold.CutPrices
public import SquareFold.PriorityBridge

/-! A common comparator for all simultaneous price conditions. Only
the finite range of scores is maximized, with no bound on coordinates. -/
@[expose] public section
namespace SquareFold.Sweep
open SquareHP SquareFold.Units

theorem best_slim (w : Word) (c : ℕ) :
    ∃ f : Slim w, ∀ g : Slim w, paid g (selected w c) ≤ paid f (selected w c) := by
  classical
  let value (f : Slim w) := paid f (selected w c)
  let S := (Finset.range (budget w+1)).filter fun n => ∃ f, n = value f
  have inside (f : Slim w) : value f ∈ S := by
    have upper := (restore f.val (selected_sub w c)).trans (budget_bound _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le upper),f,rfl⟩
  obtain ⟨n,hn,top⟩ := Finset.exists_max_image S id ⟨_,inside (Slim.blank w)⟩
  obtain ⟨f,e⟩ := (Finset.mem_filter.mp hn).2
  subst n
  exact ⟨f,fun g => top _ (inside g)⟩

noncomputable def bestCandidate : Candidate :=
  fun w c => (best_slim w c).choose.val

theorem best_thin_all (w : Word) (c : ℕ) : Thin (bestCandidate w c).pos 12 :=
  (best_slim w c).choose.property

theorem best_paid {w : Word} (c : ℕ) (f : Slim w) :
    paid f (selected w c) ≤ paid (bestCandidate w c) (selected w c) :=
  (best_slim w c).choose_spec f

theorem best_score {w : Word} (c : ℕ) (f : Slim w) :
    Slim.score c f ≤ score c (bestCandidate w c) :=
  max_le_max le_rfl (Int.ofNat_le.mpr (best_paid c f))

theorem best_seeded : Seeded bestCandidate := by
  intro w c
  obtain ⟨f,h⟩ := joint_witness_up w c
  exact h.raise (best_score c f)

theorem best_directed : PaysWinner bestCandidate := by
  intro w c _
  obtain ⟨f,h⟩ := Directed.pay_winner_up w c
  have := best_paid c f
  omega

theorem best_prior : Prior.Pays bestCandidate := by
  intro w c q
  obtain ⟨f,h⟩ := Prior.single_winner_up w c
  have := best_paid c f
  exact (h q).trans (by omega)

theorem best_priority : PrioritySearch bestCandidate := by
  intro w c
  obtain ⟨f,h⟩ := priority_witness_up w c (preferred (arms w c).1 (arms w c).2)
  exact h.raise (best_score c f)

theorem best_combo : combine bestCandidate bestCandidate = bestCandidate := by
  funext w c
  simp [combine,selectFold]

noncomputable def bestPlans (interval : (w : Word) → Fold w) :=
  makePlans interval bestCandidate (fun w => bestCandidate w (cap w))

theorem best_withPriority (interval : (w : Word) → Fold w) :
    (bestPlans interval).WithPriority := by
  have p := Plans.withPriority_of_winners best_seeded best_directed best_prior best_priority
    interval bestCandidate
  simp only [regroup,combinedPlans,best_combo] at p
  exact p

end SquareFold.Sweep
