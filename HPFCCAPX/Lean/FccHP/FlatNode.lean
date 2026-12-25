module

public import FccHP.LayoutOutput

/-! Replace dependent gate references by the actual numbers in the binary circuit description. -/
@[expose] public section
namespace FccHP.Flat
open Source Verifier Protect Layout NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {d r k n m t : ℕ} {X Y : Type}

structure Node where
  left : ℕ
  right : ℕ
  op : Bool → Bool → Bool

def entries (C : Circuit t n) (i : Fin n) : Node :=
  ⟨rank (C.left i),rank (C.right i),C.op i⟩

def view (b : Bank t) := List.ofFn (entries b.circuit)

theorem view_length (b : Bank t) : (view b).length = b.n := List.length_ofFn

theorem add (b : Bank t) (x y : b.Pin) (op : Bool → Bool → Bool) :
    view (b.gate x y op).next = view b ++ [⟨rank x,rank y,op⟩] := by
  change List.ofFn (entries (Valuation.push b.circuit x y op)) = _
  rw [List.ofFn_succ',List.concat_eq_append]
  simp only [entries,Valuation.push,Valuation.side,Valuation.selectGate_last,
    Valuation.selectGate_old,same_rank]
  rfl

def prev (t n : ℕ) := if n = 0 then 0 else t+n-1

def Ready (b : Bank t) := rank b.circuit.out = prev t b.n

theorem ready_gate (b : Bank t) (x y : b.Pin) (op : Bool → Bool → Bool) :
    Ready (b.gate x y op).next := by
  change t+b.n = prev t (b.n+1)
  simp [prev]

theorem ready_emit (b : Bank t) (v : X → b.Pin) (f : Form X) (h : Ready b) :
    Ready (f.emit b v).next := by
  cases f with
  | leaf => exact h
  | lit => exact ready_gate _ _ _ _
  | bin o l r =>
    let a := l.emit b v
    let c := r.emit a.next (a.keep ∘ v)
    exact ready_gate c.next (c.keep a.pin) c.pin o

end FccHP.Flat
