module

public import FccHP.FlatRow

/-! Compute all pin numbers in a batch using offsets. Constant-cost layers need only multiplication. -/
@[expose] public section
namespace FccHP.Flat
open Source Verifier Protect Layout NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {d r k n m t : ℕ} {X Y : Type}

theorem row_tip (b : Bank t) (v : X → b.Pin) (n : ℕ) (f : Fin n → Form X) (i : Fin n) :
    rank ((Bus.grow b v n f).atWire i) =
      tip t (b.n+before f i) (rank ∘ v) (f i) := by
  induction n generalizing b with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    let g := Form.emit b v (f 0)
    let z := Bus.grow g.next (g.keep ∘ v) k (fun i => f i.succ)
    change rank (Bus.prepend (z.keep g.pin) z.atWire i) = _
    rw [Bus.prepend_eq]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero,grow_keeps,before_zero,add_zero]
      exact exact_tip _ _ _
    | succ i =>
      have e : rank ∘ (g.keep ∘ v) = rank ∘ v := funext (fun x => emit_keeps b v _ (v x))
      rw [Fin.cons_succ,ih,e,before_succ,show g.next.n = _ from Form.emit_size b v (f 0),
        add_assoc]

theorem regular (f : Fin n → Form X) (h : ∀ j, (f j).cost = k) (i : Fin n) :
    before f i = i.val*k := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [before_zero]
    | succ i =>
      rw [before_succ,h,ih _ (fun j => h j.succ),Fin.val_succ,Nat.succ_mul,add_comm]

def uniform (t k : ℕ) (v : X → ℕ) (s : ℕ) (f : Fin n → Form X) :=
  (List.ofFn fun j => block t v (s+j.val*k) (f j)).flatten

theorem batch_eq (f : Fin n → Form X) (h : ∀ j, (f j).cost = k) (v : X → ℕ) (s t : ℕ) :
    batch t v s f = uniform t k v s f := by simp only [batch,uniform,regular f h]

end FccHP.Flat
