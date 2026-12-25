module

public import CubicHP.StackBoundedProblem

/-! Compose assignment decoders while retaining the original input and approximation parameter. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Rounds

open NPComplete.CookLevin Amplify
variable {U R : Type} {k : U → R} {x : U → Tape} {p : U → Problem}

abbrev StateInput (p : U → Problem) := (u : U) × (p u).State

def stateBits (x : U → Tape) (p : U → Problem) (q : StateInput p) :=
  pairBits (x q.1) (binary (List.ofFn q.2))

def undoInput (p : U → Problem) (F : MapStep) (q : StateInput (fun u => (F (p u)).out)) :
    StateInput p := ⟨q.1,(F (p q.1)).back q.2⟩

theorem Machines.inContext {F : MapStep} (d : Machines F) (a : Supplies k x p)
    {b : StateInput p → Tape}
    (c : Fast (fun u => k u.1) (stateBits x p) b) :
    Fast (fun u => k u.1) (stateBits x (fun u => (F (p u)).out))
      (fun u => b (undoInput p F u)) := by
  let t := fun u => (F (p u)).out
  have h := Fast.refl (fun u : StateInput t => k u.1) (stateBits x t)
  have q : Supplies (fun u => k u.1) (stateBits x t) (fun u => p u.1) :=
    h.first.trans (Fast.pull a Sigma.fst)
  exact (h.first.pair (d.back q Sigma.snd h.second)).trans (c.pull (undoInput p F))

theorem Machines.withState {W : Type}
    {F : MapStep} (d : Machines F) (h : Supplies k x p)
    (b : ∀ u, (p u).State → W) (out : W → Tape)
    (g : ∀ u, (F (p u)).out.State → W)
    (e : ∀ u y, b u ((F (p u)).back y) = g u y)
    (a : Fast (fun q => k q.1) (stateBits x p) (fun q => out (b q.1 q.2))) :
    Fast (fun q => k q.1) (stateBits x (fun u => (F (p u)).out))
      (fun q => out (g q.1 q.2)) :=
  (d.inContext h (b := fun q => out (b q.1 q.2)) a).congr (fun q => congrArg out (e q.1 q.2))

end CubicHP.Machine.Stack.Rounds
