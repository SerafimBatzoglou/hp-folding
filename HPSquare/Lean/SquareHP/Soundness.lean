module

public import SquareHP.Repair

/-! Unrestricted solution conversion for the literal square HP word.
    The decoder uses the measured positions and the finite sweep only.
    The proof splits on the deficit, but the algorithm need not do so. -/
@[expose] public section
namespace SquareHP.Rails.Instance
variable (A : Instance)

def decode (f : Fold A.word) := A.select f (A.removed f)

theorem quality (f : Fold A.word) :
    A.Feasible (A.decode f) ∧
      A.s.q ≤ (A.decode f).card + 16000*(A.s.ceiling-f.score) + 8003138 := by
  obtain ⟨m,h⟩ := A.read_packing f (A.repaired f)
  unfold decode
  refine ⟨m,?_⟩
  by_cases low : 672*(A.s.ceiling-f.score) < A.s.mobile
  · have := A.removed_count f low
    omega
  have : A.s.q ≤ 8000*(A.s.ceiling-f.score) := A.plan.high_loss f low
  omega

/-- The numerical soundness assertion of Section 1 of APX, including
    feasibility of the explicit output on every unrestricted fold. -/
theorem soundness :
    A.s.ceiling ≤ 20000000000*A.s.m ∧
    ∀ f : Fold A.word, f.score ≤ A.s.ceiling ∧ A.Feasible (A.decode f) ∧
      A.s.q ≤ (A.decode f).card + 40000*(A.s.ceiling-f.score) + 200000000 := by
  refine ⟨A.s.linear,fun f => ?_⟩
  obtain ⟨m,h⟩ := A.quality f
  exact ⟨A.upper f,m,by omega⟩

theorem scan_length :
    (Sweep.pairs (2*A.s.m+2*A.s.q)).length ≤ (4*A.s.m)^2 := by
  have := A.s.enough
  rw [Sweep.pairs,List.length_product,List.length_range,pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

end SquareHP.Rails.Instance
