module

public import FccHP.SourceTrace

/-! Append gates to one physical circuit and retain the values of every earlier wire. -/
@[expose] public section
namespace FccHP.Source
open Turing TM0 NPComplete.CookLevin
open Format (Data)
variable {u a : Data} {m n t k : ℕ} {X Y : Type}

open Verifier Protect

structure Bank (t : ℕ) where
  n : ℕ
  circuit : Circuit t n

namespace Bank

abbrev Pin (b : Bank t) := Wire t b.n
def read (b : Bank t) (w : Bits t) (p : b.Pin) := b.circuit.state w p

structure Ext (b : Bank t) where
  next : Bank t
  keep : b.Pin → next.Pin
  value : ∀ w p, next.read w (keep p) = b.read w p

variable {b : Bank t}

def same (b : Bank t) : Ext b := ⟨b,id,fun _ _ => rfl⟩

def Ext.seq (s : Ext b) (q : Ext s.next) : Ext b :=
  ⟨q.next,q.keep ∘ s.keep,fun w p => (q.value w _).trans (s.value w p)⟩

def gate (b : Bank t) (x y : b.Pin) (op : Bool → Bool → Bool) : Ext b where
  next := ⟨b.n+1,Valuation.push b.circuit x y op⟩
  keep := Valuation.keep
  value := Valuation.previous _ _ _ _

structure Single (b : Bank t) extends Ext b where
  pin : next.Pin

def Single.answer (s : Single b) (w : Bits t) := s.next.read w s.pin

def Single.merge (op : Bool → Bool → Bool) (a : Single b) (c : Single a.next) : Single b :=
  let g := gate c.next (c.keep a.pin) c.pin op
  ⟨a.toExt.seq (c.toExt.seq g),g.next.circuit.out⟩

theorem Single.merge_eq (op : Bool → Bool → Bool) (a : Single b) (c : Single a.next)
    (w : Bits t) : (a.merge op c).answer w = op (a.answer w) (c.answer w) := by
  refine (Valuation.output c.next.circuit (c.keep a.pin) c.pin op w).trans ?_
  exact congrArg₂ op (c.value w _) rfl

theorem Single.merge_n (op : Bool → Bool → Bool) (a : Single b) (c : Single a.next) :
    (a.merge op c).next.n = c.next.n + 1 := rfl

end Bank

end FccHP.Source
