module

public import FccHP.FlatStart

/-! The net before round j is needed only for its length and pin numbers. Both are available without evaluating any round. -/
@[expose] public section
namespace FccHP.Flat
open Source Verifier Protect Layout NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {d r k n m t : ℕ} {X Y : Type}

variable (idx : Cell D ≃ Fin d) (u : Data) (k r : ℕ)

def stage (j : ℕ) := unroll idx (boot idx u k r) j

def base (d k r j : ℕ) := initGates r d k + j*layerCost r d

def numbers : ℕ → Pins D r → ℕ
  | 0 => initPin idx u k r
  | j+1 => fun x => k+1+base d k r j+((address idx r x).val+1)*cost d-1

theorem turn (j : ℕ) : stage idx u k r (j+1) = stepBus idx (stage idx u k r j) :=
  Function.iterate_succ_apply' _ _ _

theorem stage_ready (j : ℕ) : Ready (stage idx u k r j).bank := by
  induction j with
  | zero => exact init_ready idx u k r
  | succ j ih =>
    rw [turn]
    exact ready_many _ _ _ (transForms idx r) ih

variable (h : limit u k ≤ r)
include h

theorem stage_size (j : ℕ) : (stage idx u k r j).bank.n = base d k r j := by
  unfold stage base
  rw [Layout.loop,total _ _ h]

theorem stage_pins (j : ℕ) : rank ∘ (stage idx u k r j).pin = numbers idx u k r j := by
  cases j with
  | zero => exact init_pin _ _ _ _
  | succ j =>
    funext x
    rw [turn]
    let p := stage idx u k r j
    have v := constant_pin p.bank p.pin _ (transForms idx r) (fixed idx r)
      (by unfold cost; omega) (address idx r x)
    have m : p.bank.n = base d k r j := stage_size idx u k r h j
    change rank ((Bus.grow p.bank p.pin _ (transForms idx r)).atWire (address idx r x)) =
      k+1+base d k r j+((address idx r x).val+1)*cost d-1
    omega

end FccHP.Flat
