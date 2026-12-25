module

public import FccHP.PortPacket

/-! Carry the owner unchanged through a call to an arbitrary raw polynomial-time transducer. -/
@[expose] public section
namespace FccHP.Port
open GraphTape (encode)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {N v m n t i j r : ℕ} {S : Type} {C : Context S} {k b : ℕ} {V : Type} [DecidableEq V]

def tag (u : Data) := unaries (get u 0 / 2)
def rest (u : Data) := Keep.strip (Keep.strip u)
def echo (f : Data → Data) (u : Data) := pairBits (tag u) (f (rest u))

theorem value (x : ℕ) : (2*x+1)/2 = x := by omega

theorem clock (x : ℕ) (a : Data) :
    Orbit.clock x a = unaries (2*x+1) ++ (unaries 0 ++ a) := by
  rw [Orbit.clock_eq,List.append_assoc]
  rfl

theorem echo_ok (f : Data → Data) (x : ℕ) (u : Data) :
    echo f (Orbit.clock x u) = Orbit.clock x (f u) := by
  rw [echo,tag,rest,clock,head,value,Keep.strip_ok,Keep.strip_ok]
  rfl

theorem echo_fast {f : Data → Data} (p : Fast f) : Fast (echo f) := by
  obtain ⟨a⟩ := Series.compile (F := fun x => tag x.2)
    (Series.unary ((root (const home 0)).divConst (by decide : 0 < 2)) (by decide))
    (by decide) (by decide)
  obtain ⟨b⟩ := Series.compile (F := fun x => Keep.strip x.2)
    (Keep.strip_word home) (by decide) (by decide)
  obtain ⟨m⟩ := p
  obtain ⟨c⟩ := Keep.both a.unary ((b.unary.comp b.unary).comp m)
  exact ⟨Keep.retype c id (fun _ => rfl) (fun _ => rfl)⟩

end FccHP.Port
