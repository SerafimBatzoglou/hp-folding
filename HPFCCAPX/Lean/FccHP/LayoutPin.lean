module

public import FccHP.LayoutRank

/-! Compute all output pin numbers from the dimensions and position alone. -/
@[expose] public section
namespace FccHP.Layout
open Source Verifier Protect NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {d r k n m t : ℕ} {X Y : Type}

theorem constant_pin (b : Bank t) (v : X → b.Pin) (n : ℕ) (f : Fin n → Form X)
    (h : ∀ i, (f i).cost = k) (p : 0 < k) (i : Fin n) :
    rank ((Bus.grow b v n f).atWire i) + 1 = t+b.n+(i.val+1)*k := by
  induction n generalizing b with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    let g := Form.emit b v (f 0)
    let z := Bus.grow g.next (g.keep ∘ v) m (fun i => f i.succ)
    have e : g.next.n = b.n + k := (Form.emit_size _ _ _).trans (by rw [h])
    change rank (Bus.prepend (z.keep g.pin) z.atWire i) + 1 = _
    rw [Bus.prepend_eq]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero,grow_keeps]
      have a : rank g.pin + 1 = t + g.next.n := last_gate _ _ _ (by rw [h]; exact p)
      rw [a,e]
      simp [add_assoc]
    | succ i =>
      rw [Fin.cons_succ,ih _ _ _ (fun j => h j.succ),e]
      rw [Fin.val_succ,Nat.succ_mul (i.val+1)]
      omega

theorem output_pin (idx : Cell D ≃ Fin d) (u : Data) (k L T : ℕ) (j : Fin (L+T+1)) :
    rank ((outputs idx u k L T).pin j) + 1 + (L+T-j.val)*(1+d*(1+1)) =
      k+1+(outputs idx u k L T).bank.n := by
  let b := unroll idx (boot idx u k (Source.radius L T)) T
  let f := fun i : Fin (L+T+1) =>
    observeBit idx (loc (Source.radius L T) i.val) (fun s => s.getD false)
  have e (i : Fin (L+T+1)) : (f i).cost = 1+d*(1+1) := existsCost _ _ (fun _ => rfl)
  have q : rank ((outputs idx u k L T).pin j) + 1 =
      k+1+b.bank.n+(j.val+1)*(1+d*(1+1)) :=
    constant_pin b.bank b.pin _ f e (by omega) j
  rw [q,outputs,constant _ _ f e,add_assoc _ ((j.val+1)*_),← add_mul]
  rw [show j.val+1+(L+T-j.val) = L+T+1 by omega]
  exact Nat.add_assoc _ _ _

end FccHP.Layout
