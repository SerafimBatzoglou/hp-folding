module

public import CubicHP.StackRoundSize

/-! The two machine obligations for a transformation with a dependent assignment decoder. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Rounds

open NPComplete.CookLevin Amplify

abbrev MapStep := ∀ p : Problem, Step p

abbrev Query (F : MapStep) := (p : Problem) × (F p).out.State

def encode (F : MapStep) (q : Query F) := pairBits (problemBits q.1) (binary (List.ofFn q.2))
def decode (F : MapStep) (q : Query F) := List.ofFn ((F q.1).back q.2)

structure Machines (F : MapStep) : Prop where
  forward : Poly problemBits problemBits (fun p => (F p).out)
  backward : Poly (encode F) binary (decode F)

variable {F : MapStep} {U R : Type} {k : U → R} {x : U → Tape} {p : U → Problem}

theorem Machines.map (h : Machines F) (a : Supplies k x p) :
    Supplies k x (fun u => (F (p u)).out) :=
  Fast.call (v := p) a h.forward

theorem Machines.back (h : Machines F) (a : Supplies k x p)
    (y : ∀ u, (F (p u)).out.State) (b : Fast k x (fun u => binary (List.ofFn (y u)))) :
    Fast k x (fun u => binary (List.ofFn ((F (p u)).back (y u)))) :=
  Fast.call (v := fun u => (⟨p u,y u⟩ : Query F)) (Fast.pair a b) h.backward

variable {L C : ℕ} {A : Amplifier L C} {n : U → ℕ}

theorem prefix_fast (h : Machines A.step) (a : Supplies k x p)
    (len : Count k x n) (hi : ∀ u, n u ≤ Amplifier.rounds (p u)) :
    Supplies k x (fun u => (A.run (p u) (n u)).out) := by
  let s := fun u i => problemBits (A.run (p u) i).out
  apply Fast.fold (a := s) len a (forward_size A a hi)
  exact h.map (p := fun v : Visit n => (A.run (p v.1) v.2.val).out) (Advance.state k x n s)

end CubicHP.Machine.Stack.Rounds
