module

public import CubicHP.StackLoop

/-! Polynomial time for stopping loops with a bound on the sizes of reached states. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Polynomial
variable {U R : Type} {k : U → R} {x : U → Tape}

abbrev Visit (n : U → ℕ) := (u : U) × Fin (n u+1)

def RangeBound (k : U → R) (x : U → Tape) (n : U → ℕ) (s : U → ℕ → Tape) :=
  ∀ r, ∃ P : Polynomial ℕ, ∀ u, k u = r → ∀ i, i ≤ n u → (s u i).length ≤ P.eval (x u).length

/-- The iteration count and the sizes of visited states may depend on the
    instance. A visit is charged only at a reachable state. -/
theorem Fast.iterate {n : U → ℕ} {s : U → ℕ → Tape}
    (start : Fast k x (fun u => s u 0))
    (length : Bounds k x n) (space : RangeBound k x n s)
    (step : Fast (fun v : Visit n => k v.1) (fun v => s v.1 v.2.val)
      (fun v => tick (s v.1) (n v.1) v.2.val)) :
    Fast k x (fun u => s u (n u + 1)) := by
  obtain ⟨p,a⟩ := start
  obtain ⟨q,b⟩ := step
  refine ⟨p ;;ₛ again q,fun r => ?_⟩
  obtain ⟨P,c⟩ := a r
  obtain ⟨Q,d⟩ := b r
  obtain ⟨L,e⟩ := length r
  obtain ⟨S,g⟩ := space r
  refine ⟨P + (L+C 1)*(Q.comp S+C 1) + C 5,fun u h => ?_⟩
  let m := Q.eval (S.eval (x u).length)
  have i : ∀ i, i ≤ n u → Acts q (s u i) (tick (s u) (n u) i) m := by
    intro j hj
    exact (d ⟨u,⟨j,Nat.lt_succ_of_le hj⟩⟩ h).weaken (eval_mono_nat Q (g u h j hj))
  have put : Acts (.put .data true) (s u 0) (true::s u 0) 1 :=
    fun _ => ⟨1,le_rfl,put_data _ _ _ _ _⟩
  have w := (c u h).seq (put.seq (loop_run q _ _ m i))
  apply w.weaken
  simp only [eval_add,eval_mul,eval_C,eval_comp]
  have := Nat.mul_le_mul_right (m+1) (Nat.add_le_add_right (e u h) 1)
  unfold m at *
  omega

end CubicHP.Machine.Stack
