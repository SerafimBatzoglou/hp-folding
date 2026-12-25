module

public import CubicHP.StackCompile

/-! Link the numerical setup and flat gate output to the original APX instance at each valid threshold. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Layout

open Wires.Layout BinarySource Ratios Amplify
variable {T : Task} (A : T.Approximation) (H : Hardware T)
  {U : Type} {x : U → Tape} {r : U → Factor} {i : U → T.Input}
  {j : ∀ u, Fin (Machine.levels A (r u))}

theorem threshold_compile (s : Scale.Setup A H r x i (fun u => (j u).val))
    (h : Emits r x (fun u => program H (i u) A (r u) (j u))) :
    Supplies r x (fun u => instanceAt (H.family A (r u) (i u)) (j u)) := by
  have a : Emits r x (fun u => lower (H.family A (r u) (i u) (j u))) := by
    simpa only [family] using h
  exact Emits.compiled (n := fun u => bits (length A (i u)))
    (c := fun u => H.family A (r u) (i u) (j u)) a (s.len.add s.len.succ)

end CubicHP.Machine.Stack.Layout
