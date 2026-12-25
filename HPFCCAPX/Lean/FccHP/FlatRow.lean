module

public import FccHP.FlatPostorder

/-! The prefix of formula costs gives the start of every block, including nonuniform initial rows. -/
@[expose] public section
namespace FccHP.Flat
open Source Verifier Protect Layout NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {d r k n m t : ℕ} {X Y : Type}

def before (f : Fin n → Form X) (j : Fin n) : ℕ :=
  ∑ i, if i < j then (f i).cost else 0

theorem before_zero (f : Fin (n+1) → Form X) : before f 0 = 0 := by
  simp [before]

theorem before_succ (f : Fin (n+1) → Form X) (i : Fin n) :
    before f i.succ = (f 0).cost + before (fun j => f j.succ) i := by
  rw [before,Fin.sum_univ_succ]
  simp [before]

def batch (t : ℕ) (v : X → ℕ) (s : ℕ) (f : Fin n → Form X) :=
  (List.ofFn fun j => block t v (s+before f j) (f j)).flatten

theorem batch_cons (t : ℕ) (v : X → ℕ) (s : ℕ) (f : Fin (n+1) → Form X) :
    batch t v s f = block t v s (f 0) ++
      batch t v (s+(f 0).cost) (fun i => f i.succ) := by
  unfold batch
  rw [List.ofFn_succ,List.flatten_cons]
  simp only [before_zero,add_zero,before_succ,add_assoc]

theorem ready_many (b : Bank t) (v : X → b.Pin) (n : ℕ) (f : Fin n → Form X) (h : Ready b) :
    Ready (Bus.grow b v n f).next := by
  induction n generalizing b with
  | zero => exact h
  | succ k ih =>
    let g := Form.emit b v (f 0)
    exact ih g.next (g.keep ∘ v) (fun j => f j.succ) (ready_emit _ _ _ h)

theorem row (b : Bank t) (v : X → b.Pin) (n : ℕ) (f : Fin n → Form X) (h : Ready b) :
    view (Bus.grow b v n f).next = view b ++ batch t (rank ∘ v) b.n f := by
  induction n generalizing b with
  | zero => simp [batch,Bus.grow,Bank.same]
  | succ k ih =>
    let g := Form.emit b v (f 0)
    let tail := fun i : Fin k => f i.succ
    change view (Bus.grow g.next (g.keep ∘ v) k tail).next = _
    have e : rank ∘ (g.keep ∘ v) = rank ∘ v := funext (fun x => emit_keeps b v _ (v x))
    rw [ih _ _ _ (ready_emit b v (f 0) h),e,batch_cons]
    rw [show view g.next = _ from postorder b v (f 0) h,
      show g.next.n = _ from Form.emit_size b v (f 0),List.append_assoc]

end FccHP.Flat
