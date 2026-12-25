module

public import FccHP.SourceFormula

/-! Append a rectangular bank of outputs without copying the previous circuit. -/
@[expose] public section
namespace FccHP.Source
open Turing TM0 NPComplete.CookLevin
open Format (Data)
variable {u a : Data} {m n t k : ℕ} {X Y : Type}

open Verifier Protect

structure Bus (t : ℕ) (X : Type) where
  bank : Bank t
  pin : X → bank.Pin

namespace Bus

def read (p : Bus t X) (w : Bits t) := p.bank.read w ∘ p.pin

def reindex (p : Bus t X) (g : Y → X) : Bus t Y := ⟨p.bank,p.pin ∘ g⟩

structure Many (b : Bank t) (n : ℕ) extends Bank.Ext b where
  atWire : Fin n → next.Pin

/-- Strict evaluation of nested Fin.cons may visit unused tail entries. -/
def prepend (x : X) (f : Fin n → X) (i : Fin (n+1)) :=
  if h : i.val = 0 then x else f ⟨i.val-1,by omega⟩

theorem prepend_eq (x : X) (f : Fin n → X) (i : Fin (n+1)) :
    prepend x f i = Fin.cons (α := fun _ : Fin (n+1) => X) x f i := by
  cases i using Fin.cases with
  | zero => simp [prepend]
  | succ i => simp [prepend]

def grow (b : Bank t) (v : X → b.Pin) :
    (n : ℕ) → (Fin n → Form X) → Many b n
  | 0, _ => ⟨b.same,Fin.elim0⟩
  | k+1, f =>
    let g := Form.emit b v (f 0)
    let z := grow g.next (g.keep ∘ v) k (fun i => f i.succ)
    ⟨g.toExt.seq z.toExt,prepend (z.keep g.pin) z.atWire⟩

theorem grow_read (b : Bank t) (v : X → b.Pin) (n : ℕ) (f : Fin n → Form X)
    (w : Bits t) (i : Fin n) :
    (grow b v n f).next.read w ((grow b v n f).atWire i) =
      (f i).value (b.read w ∘ v) := by
  induction n generalizing b with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    let g := Form.emit b v (f 0)
    let z := grow g.next (g.keep ∘ v) k (fun i => f i.succ)
    change z.next.read w (prepend (z.keep g.pin) z.atWire i) = _
    rw [prepend_eq]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero,z.value]
      exact Form.emit_eq b v _ w
    | succ i =>
      rw [Fin.cons_succ]
      have h := ih g.next (g.keep ∘ v) (fun i => f i.succ) i
      have e : g.next.read w ∘ (g.keep ∘ v) = b.read w ∘ v :=
        funext (fun x => g.value w _)
      rw [e] at h
      exact h

theorem grow_size (b : Bank t) (v : X → b.Pin) (n : ℕ) (f : Fin n → Form X) :
    (grow b v n f).next.n = b.n + ∑ i, (f i).cost := by
  induction n generalizing b with
  | zero => simp [grow,Bank.same]
  | succ k ih =>
    let g := Form.emit b v (f 0)
    change (grow g.next (g.keep ∘ v) k (fun i => f i.succ)).next.n = _
    rw [ih,Fin.sum_univ_succ,show g.next.n = _ from Form.emit_size b v (f 0)]
    omega

end Bus

end FccHP.Source
