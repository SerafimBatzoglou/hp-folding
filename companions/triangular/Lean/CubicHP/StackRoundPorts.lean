module

public import CubicHP.StackMajority

/-! Reduce both programs for one amplification round to normalized port lookup and occurrence voting. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Rounds

open Amplify PortWalk
variable {D : ℕ} {B : Type} [Fintype B] [Inhabited B] [DecidableEq B]
    (N : Normalizer B D)

def Local :=
  ∀ (U : Type) (x : U → Tape) (p : U → Problem),
    Supplies (fun _ => ()) x p →
    Walks.Ports (fun _ => ()) x (fun u => Numbering.fin (N.n (p u))) (fun u => N.system (p u))

def Dimensions :=
  ∀ (U : Type) (x : U → Tape) (p : U → Problem),
    Supplies (fun _ => ()) x p → Count (fun _ => ()) x (fun u => N.n (p u))

def Voting :=
  ∀ (U : Type) (x : U → Tape) (p : U → Problem)
    (y : ∀ u, Fin (N.n (p u)) → Triple),
    Supplies (fun _ => ()) x p → Positions.Labels (fun _ => ()) x y →
    Fast (fun _ => ()) x (fun u => binary (List.ofFn (N.back (p u) (y u))))

variable {N}

theorem one_forward (size : Dimensions N) (port : Local N) :
    Poly problemBits problemBits (fun p => (N.step p).out) := by
  have x : Supplies (fun _ => ()) problemBits id := Fast.refl _ _
  have g : Walks.Available (fun _ => ()) problemBits (fun p => Numbering.fin (N.n p)) N.system :=
    ⟨size _ _ id x,fun W f z h => port W z f h⟩
  exact Fast.poly () (g.compile N.ports triples (stretch D))

theorem one_reverse (size : Dimensions N) (port : Local N) (vote : Voting N) :
    Poly (encode N.step) binary (decode N.step) := by
  let key := fun _ : Query N.step => ()
  have r := Fast.refl key (encode N.step)
  have h : Supplies key (encode N.step) Sigma.fst := r.first
  let y := fun q : Query N.step => (N.system q.1).recover
    (Numbering.fin (N.n q.1)) N.ports triples (stretch D) q.2
  apply Fast.poly ()
  apply vote _ _ Sigma.fst y h
  intro W f z a src idx
  let p := fun w => (f w).1
  have b : Supplies (fun _ => ()) z p := src.trans (Fast.pull h f)
  have t := src.trans (r.second.pull f)
  exact (port W z p b).recover (p := a) (size W z p b) N.ports triples (stretch D)
    (fun w => (f w).2) t idx

theorem of_local (size : Dimensions N) (port : Local N) (vote : Voting N) :
    Machines N.step :=
  ⟨one_forward size port,one_reverse size port vote⟩

end CubicHP.Machine.Stack.Rounds
