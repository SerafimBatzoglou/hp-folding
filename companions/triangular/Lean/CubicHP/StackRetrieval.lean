module

public import CubicHP.StackUnpad

/-! Projection and first-flag recovery on any assignment of an actual unamplified threshold system. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open NPComplete.CookLevin BinarySource Amplify
variable {T : Task} (A : T.Approximation) (H : Hardware T)

def problem (z : Input A) := instanceAt (H.family A z.ratio z.src) z.test

def recover (z : Input A) (y : (problem A H z).State) :=
  BinarySource.extract (length A z.src) ((H.family A z.ratio z.src z.test).compile.values y)

variable {U : Type} {x : U → Tape} {z : U → Input A}

theorem recovery (pre : Fast (fun u => (z u).ratio) x (fun u => payload A (z u)))
    (y : ∀ u, (problem A H (z u)).State)
    (post : Fast (fun u => (z u).ratio) x (fun u => binary (List.ofFn (y u)))) :
    Fast (fun u => (z u).ratio) x (fun u => binary (recover A H (z u) (y u))) := by
  have len := count_from (ready A H).len pre
  have gates := count_from (row_count A H) pre
  apply Fast.from_compiled (p := fun u => H.family A (z u).ratio (z u).src (z u).test)
    (b := y) len _ post
  apply gates.congr
  intro u
  rw [block,← Wires.Layout.family,Wires.Layout.size]

abbrev Decoding := (z : Input A) × (problem A H z).State
def data (d : Decoding A H) := pairBits (payload A d.1) (binary (List.ofFn d.2))

theorem candidate_fast : Fast (fun d => d.1.ratio) (data A H)
    (fun d => binary (recover A H d.1 d.2)) := by
  have h := Fast.refl (fun d : Decoding A H => d.1.ratio) (data A H)
  exact recovery A H (z := Sigma.fst) h.first Sigma.snd h.second

end CubicHP.Machine.Stack.Pins
