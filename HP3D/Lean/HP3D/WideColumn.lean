module

public import HP3D.DepthTail

/-! Check an explicit vector of packed digits once. Later dot products can use its integer literal directly. -/
@[expose] public section
namespace HP3D.Wide
open Finset

def test (k n b v : ℕ) (f : ℕ → ℕ) :=
  decide (pack k (digit k v) n = v) &&
    Check.every n fun i => decide (f i = digit k v i) && decide (digit k v i ≤ b)

theorem tested {k n b v : ℕ} {f : ℕ → ℕ} (h : test k n b v f = true) :
    Represents k n ⟨v,b⟩ (fun i => f i) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,Check.every_spec] at h
  constructor
  · have a := pack_eq k n (digit k v)
    rw [h.1] at a
    refine a.trans ?_
    unfold encode
    apply sum_congr rfl
    intro i hi
    simp only [(h.2 i (mem_range.mp hi)).1]
  intro i hi
  rw [abs_of_nonneg (Int.natCast_nonneg _),(h.2 i hi).1]
  exact_mod_cast (h.2 i hi).2

end HP3D.Wide

namespace HP3D.Profile.Runs.Depth

def sample (j m : ℕ) : ℕ :=
  if m < 3 then 0 else
  if m = 1027 then 3*(key j).unit else value (key j) m

end HP3D.Profile.Runs.Depth
