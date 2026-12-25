module

public import FccHP.StreamRestore

/-! Exact sizes for the regularly repeated gate blocks. -/
@[expose] public section
namespace FccHP.Layout
open Source Verifier Protect NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {d r k n m t : ℕ} {X Y : Type}

theorem disj (f : Y → Form X) (l : List Y) (h : ∀ y, (f y).cost = k) :
    (Form.anyOf f l).cost = 1+l.length*(k+1) := by
  induction l with
  | nil => simp [Form.anyOf,Form.cost]
  | cons y l ih =>
    rw [Form.anyOf,Form.cost,h,ih,List.length_cons,Nat.succ_mul]
    omega

theorem existsCost (idx : Y ≃ Fin n) (f : Y → Form X) (h : ∀ y, (f y).cost = k) :
    (Form.someOf idx f).cost = 1+n*(k+1) := by
  simpa only [Form.someOf,List.length_finRange] using disj (f ∘ idx.symm)
    (List.finRange n) (fun _ => h _)

theorem constant (b : Bus t X) (idx : Y ≃ Fin n) (f : Y → Form X) (h : ∀ y, (f y).cost = k) :
    (b.layer idx f).bank.n = b.bank.n + n*k := by
  unfold Bus.layer
  rw [Bus.grow_size]
  simp [h]

variable (idx : Cell D ≃ Fin d)

theorem step (b : Bus t (Pins D r)) :
    (stepBus idx b).bank.n = b.bank.n + layerCost r d := by
  apply constant
  intro y
  apply existsCost
  intro j
  apply existsCost
  intro l
  rfl

theorem loop (b : Bus t (Pins D r)) (T : ℕ) :
    (unroll idx b T).bank.n = b.bank.n + T * layerCost r d := by
  unfold unroll
  induction T with
  | zero => simp
  | succ T ih => rw [Function.iterate_succ_apply',step,ih,Nat.succ_mul,add_assoc]

theorem finalCost (u : Data) (k L T : ℕ) :
    (outputs idx u k L T).bank.n =
      (boot idx u k (radius L T)).bank.n + T * layerCost (radius L T) d + (L+T+1)*(1+d*(1+1)) := by
  rw [← loop]
  apply constant
  intro j
  apply existsCost
  exact fun _ => rfl

end FccHP.Layout
