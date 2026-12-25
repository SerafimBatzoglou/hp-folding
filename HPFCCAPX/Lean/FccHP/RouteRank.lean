module

public import FccHP.RouteSpan

/-! Decreasing Y with the join index used to break ties. -/
@[expose] public section
namespace FccHP.Route
variable {k : ℕ} {i j : Fin k} {t : Fin k → Tip}

def Ahead (t : Fin k → Tip) (i j : Fin k) :=
  (t j).y < (t i).y ∨ ((t j).y = (t i).y ∧ i.val < j.val)

instance : Decidable (Ahead t i j) := by unfold Ahead; infer_instance

def earlier (t : Fin k → Tip) (j : Fin k) := Finset.univ.filter (fun i => Ahead t i j)
def rank (t : Fin k → Tip) (j : Fin k) : ℤ := ((earlier t j).card : ℤ)+1

@[simp] theorem mem_earlier : i ∈ earlier t j ↔ Ahead t i j := by simp [earlier]

theorem rank_range (t : Fin k → Tip) (j : Fin k) : 0 < rank t j ∧ rank t j ≤ k := by
  have le : (earlier t j).card < k := by
    have ss : earlier t j ⊂ Finset.univ := by
      refine ⟨Finset.subset_univ _,fun sub => ?_⟩
      have m := sub (Finset.mem_univ j)
      simp [Ahead] at m
    simpa using Finset.card_lt_card ss
  unfold rank
  omega

theorem ahead_lt (h : Ahead t i j) : rank t i < rank t j := by
  have ss : earlier t i ⊂ earlier t j := by
    constructor
    · intro u m
      rw [mem_earlier] at m ⊢
      unfold Ahead at *
      omega
    · intro sub
      have m := sub (mem_earlier.mpr h)
      simp [Ahead] at m
  have := Finset.card_lt_card ss
  unfold rank
  omega

theorem ahead_or (t : Fin k → Tip) (ne : i ≠ j) : Ahead t i j ∨ Ahead t j i := by
  unfold Ahead
  omega

theorem rank_ne (t : Fin k → Tip) (ne : i ≠ j) : rank t i ≠ rank t j := by
  rcases ahead_or t ne with a|a
  · exact (ahead_lt a).ne
  · exact (ahead_lt a).ne'

theorem split_approaches {h H z z' : ℤ} {x : Site} {s : Bool}
    (inj : Function.Injective t) (low : ∀ i, (t i).y < H) (ne : i ≠ j)
    (a : Approach s h H (rank t i) z (t i) x)
    (b : Approach s h H (rank t j) z' (t j) x) : False := by
  rcases ahead_or t ne with c|c
  · exact ranked a b (low i) (low j) (inj.ne ne) (ahead_lt c) (by unfold Ahead at c; omega)
  · exact ranked b a (low j) (low i) (inj.ne ne.symm) (ahead_lt c) (by unfold Ahead at c; omega)

end FccHP.Route
