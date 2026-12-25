module

public import CubicHP.StackCutoff

/-! Generate the actual objective threshold from the request, threshold index and source input. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Scale

open NPComplete.CookLevin Computability Polynomial
variable {U R : Type} {k : U → R} {x : U → Tape} {n m : U → ℕ}

open Ratios BinarySource

theorem powers_at {r : U → Factor} {j : U → ℕ}
    (g : Factor → ℕ) (b : Factor → ℕ) (pos : ∀ z, 0 < g z)
    (M : Count r x (fun u => g (r u))) (J : Count r x j)
    (h : ∀ u, j u ≤ b (r u)) :
    Count r x (fun u => g (r u) ^ j u) := by
  apply powers M J (fun _ => pos _)
  intro z
  refine ⟨Polynomial.C (g z ^ b z),fun u e => ?_⟩
  dsimp only
  rw [eval_C,← e]
  exact Nat.pow_le_pow_right (pos _) (h u)

theorem seed_limit {T : Task} (A : T.Approximation) {r : U → Factor} {i : U → T.Input}
    {j : U → ℕ} (req : Fast r x (fun u => request (r u)))
    (src : Fast r x (fun u => T.enc (i u))) (J : Count r x j)
    (h : ∀ u, j u < Machine.levels A (r u)) :
    Fast r x (fun u =>
      let v := precision A.B (r u)
      encodeNat (Wires.limit T.maximize ((v+1)^j u) (v^j u) (T.value (i u).val (A.seed (i u))))) := by
  have v := precision_call A.B req
  have a := powers_at (fun z => precision A.B z+1) (Machine.levels A)
    (fun _ => Nat.succ_pos _) v.succ J (fun u => (h u).le)
  have b := powers_at (precision A.B) (Machine.levels A)
    (fun _ => Nat.succ_pos _) v J (fun u => (h u).le)
  exact limit a b (fun _ => Nat.pow_pos (Nat.succ_pos _))
    (fun _ => Nat.pow_pos (Nat.succ_pos _)) (seedValue A src) T.maximize

end CubicHP.Machine.Stack.Scale
