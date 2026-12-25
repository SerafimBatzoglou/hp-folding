module

public import FccHP.SourceUpdate

/-! Exactly T shared layers suffice even for machines that stop early. -/
@[expose] public section
namespace FccHP.Source
open Turing TM0 NPComplete.CookLevin
open Format (Data)
variable {u a : Data} {m n t k : ℕ} {X Y : Type}

open Verifier Protect

variable {D : Device} {r d : ℕ} (idx : Cell D ≃ Fin d)

def unroll (idx : Cell D ≃ Fin d) (b : Bus t (Pins D r)) (T : ℕ) :=
  (stepBus idx)^[T] b

theorem unroll_eq {v : Row D r} {b : Bus t (Pins D r)} {w : Bits t}
    (h : tracksBits b w v) (T : ℕ) :
    tracksBits (unroll idx b T) w ((advance D r)^[T] v) := by
  unfold unroll
  induction T with
  | zero => exact h
  | succ T ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact step_eq idx ih

def layerCost (r d : ℕ) := (r+r+1)*d*(1+d*((1+d*(1+1))+1))

theorem unroll_size (b : Bus t (Pins D r)) (T : ℕ) :
    (unroll idx b T).bank.n ≤ b.bank.n + T * layerCost r d := by
  unfold unroll
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul,← add_assoc]
    exact (Bus.layer_bound _ _ _ (table_size idx)).trans (Nat.add_le_add_right ih _)

def observeBit (idx : Cell D ≃ Fin d) (j : Axis r) (f : Symbol → Bool) : Form (Pins D r) :=
  Form.someOf idx fun y => .bin (fun p _ => p && f y.2) (.leaf (j,y)) (.leaf (j,y))

theorem observeBit_eq (v : Row D r) (j : Axis r) (f : Symbol → Bool) :
    (observeBit idx j f).value (litRow v) = f (v j).2 := by
  apply Bool.eq_iff_iff.mpr
  simp only [observeBit,Form.some_spec,Form.value,litRow,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨x,rfl,h⟩
    exact h
  exact fun h => ⟨_,rfl,h⟩

theorem observeBit_size (j : Axis r) (f : Symbol → Bool) :
    (observeBit idx j f).cost ≤ 1+d*(1+1) := by
  apply Form.some_size
  intro y
  exact le_rfl

end FccHP.Source
