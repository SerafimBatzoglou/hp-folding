module

public import CubicHP.StackMap

/-! Separate presence and value tracks for a tape half. Blank and binary zero remain distinct. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Simulate

open NPComplete.CookLevin Sim

def bits (x : Cells) : Tape := x.map (fun a => a.getD false)
def mask (x : Cells) : Tape := x.map Option.isSome
def side (x : Cells) := pairBits (mask x) (bits x)
def letter (a : Symbol) : Tape := [a.isSome,a.getD false]

theorem letter_inj : Function.Injective letter := by
  rintro (_|(_|_)) (_|(_|_)) h <;> first | rfl | contradiction

theorem side_size (x : Cells) : (side x).length = 3*x.length+1 := by
  simp only [side,pairBits_length,bits,mask,List.length_map]
  omega

theorem input_bits (x : Tape) : bits (tapeSymbols x) = x := by
  simp [bits,tapeSymbols,Function.comp_def]

variable {U R : Type} {k : U → R} {x : U → Tape} {l : U → Cells} {a : U → Symbol}

def Access (k : U → R) (x : U → Tape) (l : U → Cells) :=
  Fast k x (fun u => side (l u))

theorem load (k : U → R) (x : U → Tape) : Access k x (fun u => tapeSymbols (x u)) := by
  have r := Fast.refl k x
  apply ((r.map (fun _ => true)).pair r).congr
  intro u
  simp [side,mask,tapeSymbols,bits,Function.comp_def]

namespace Access

theorem flags (h : Access k x l) : Fast k x (fun u => mask (l u)) := Fast.first h
theorem data (h : Access k x l) : Fast k x (fun u => bits (l u)) := Fast.second h

theorem tail (h : Access k x l) : Access k x (fun u => (l u).tail) := by
  apply (h.flags.tail.pair h.data.tail).congr
  intro u
  simp [side,bits,mask]

theorem top (h : Access k x l) : Fast k x (fun u => letter (l u).headI) := by
  apply ((h.flags.inspect (fun o => o.getD false)).append
    (h.data.inspect (fun o => o.getD false))).congr
  intro u
  cases l u <;> rfl

theorem addFixed (h : Access k x l) (b : Symbol) :
    Access k x (fun u => add b (l u)) := by
  have p := ((Fast.const k x [b.isSome]).append h.flags).pair
    ((Fast.const k x [b.getD false]).append h.data)
  have e := (h.flags.equals []).guard (Fast.const k x (side (add b []))) p
  apply e.congr
  intro u
  dsimp only
  cases l u with
  | nil => rfl
  | cons c t =>
    rw [show add b (c::t) = b::c::t by simp [add]]
    rfl

theorem prepend (h : Access k x l) (g : Fast k x (fun u => letter (a u))) :
    Access k x (fun u => add (a u) (l u)) := by
  apply Fast.casesOf letter_inj g
  intro b
  have t : Access (fun u : {v // a v = b} => k u.val) (fun u => x u.val)
      (fun u => l u.val) := Fast.pull h Subtype.val
  exact Fast.congr (t.addFixed b) fun u => by dsimp; rw [u.property]

end Access

end CubicHP.Machine.Stack.Simulate
