module

public import FccHP.TorusPerfect

/-! Quantitative reduction from bounded balanced matching. No
assumption on the missing fraction is needed for recovery. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}
variable {n m : ℕ} {M : Scheme n m} {i j : Fin m}
  {a b c : Node n m} {e : Arc n m}
variable {F H : Face n m}
variable {k l r : Index n m}
variable {k' l' r' : Index n m} {c₀ : Selection (count n m)}
  {L : Finset (Fin m)} {A : Finset (Face n m)}

theorem Bounded.size (h : Bounded M) : m ≤ 6*n := by
  let fiber (v : Fin n) := Finset.univ.filter (fun i => M i 0 = v)
  have sub : Finset.univ ⊆ Finset.univ.biUnion fiber := by
    intro i _
    exact Finset.mem_biUnion.mpr ⟨M i 0,Finset.mem_univ _,by simp [fiber]⟩
  have l := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  have u : ∑ v, (fiber v).card ≤ ∑ _ : Fin n, 6 :=
    Finset.sum_le_sum (fun i _ => h 0 i)
  simpa [mul_comm] using l.trans u

theorem Bounded.bounds (h : Bounded M) : count n m ≤ 1896*n ∧ labels n m ≤ 2268*n := by
  have := h.size
  unfold count labels
  omega

theorem relative_loss (full : Full M) (h : Bounded M) (ok : (graph M).Packing c₀) {K : ℕ}
    (few : 5688*K*(count n m-c₀.size) < count n m) :
    K*(n-(recover M c₀).card) < n := by
  have a := (recovery full ok).2
  have l := Nat.mul_le_mul_left K a
  rw [mul_left_comm] at l
  have t := few.trans_le h.bounds.1
  rw [Nat.mul_assoc] at t
  omega

end FccHP.Torus
