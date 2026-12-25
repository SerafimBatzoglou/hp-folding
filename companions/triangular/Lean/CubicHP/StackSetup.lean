module

public import CubicHP.StackGateBits

/-! Generate all instance-dependent integer inputs to the direct threshold circuit construction. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Scale

open Computability Ratios BinarySource Hardware

variable {T : Task} (A : T.Approximation) (H : Hardware T)
  {U : Type} {x : U → Tape} {r : U → Factor} {i : U → T.Input} {j : U → ℕ}

def cutoff (r : Factor) (i : T.Input) (j : ℕ) :=
  let v := precision A.B r
  Wires.limit T.maximize ((v+1)^j) (v^j) (T.value i.val (A.seed i))

/-- The arithmetical inputs of the family compiler, including timing and bit limits. -/
structure Setup (r : U → Factor) (x : U → Tape) (i : U → T.Input) (j : U → ℕ) : Prop where
  len : Count r x (fun u => length A (i u))
  total : Count r x (fun u => Machine.levels A (r u))
  test : Count r x (fun u => H.testTime (i u) (length A (i u)))
  score : Count r x (fun u => H.scoreTime (i u) (length A (i u)))
  width : Count r x (fun u => H.width (i u) (length A (i u)))
  bound : Count r x (fun u => (H.budget A.bound).eval (i u).val.length)
  limit : Fast r x (fun u => encodeNat (cutoff A (r u) (i u) (j u)))
  final : ∀ b, Fast r x (fun u =>
    [Wires.interpret T.maximize ((precision A.B (r u)+1)^j u) (T.value (i u).val (A.seed (i u))) b])

theorem setup (req : Fast r x (fun u => request (r u)))
    (src : Fast r x (fun u => T.enc (i u))) (idx : Count r x j)
    (valid : ∀ u, j u < Machine.levels A (r u)) : Setup A H r x i j := by
  have a := length_call A src
  have b : Count r x (fun u => (i u).val.length) := by
    apply (Count.len src).congr
    intro u
    simp [Task.enc]
  have s : Count r x (fun u => span (i u) (length A (i u))) :=
    (((Count.const r x 2).mul b).succ).add a
  exact ⟨a,levels_call A.B req,s.eval H.test.time,s.eval H.score.time,
    s.add (s.eval H.score.time),b.eval (H.budget A.bound),seed_limit A req src idx valid,
    fun b' => interpret_gate (fun _ => Nat.pow_pos (Nat.succ_pos _)) (seedValue A src) _ b'⟩

end CubicHP.Machine.Stack.Scale
