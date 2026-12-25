module

public import FccHP.FlatPins

/-! Compute the initial layer and its pins directly from the fixed machine alphabet and the input. -/
@[expose] public section
namespace FccHP.Flat
open Source Verifier Protect Layout NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {d r k n m t : ℕ} {X Y : Type}

variable (idx : Cell D ≃ Fin d) (u : Data) (k r : ℕ)

def initForms := (first (D := D) u k) ∘ (address idx r).symm

def initNodes := batch (k+1) Fin.val 0 (initForms idx u k r)

def initPin (x : Pins D r) :=
  let i := address idx r x
  tip (k+1) (before (initForms idx u k r) i) Fin.val (initForms idx u k r i)

theorem init_view : view (boot idx u k r).bank = initNodes idx u k r := by
  let p := Bus.start (by omega : 0 < k+1)
  have h : Ready p.bank := rfl
  change view (Bus.grow p.bank p.pin _ (initForms idx u k r)).next = _
  rw [row _ _ _ _ h,show view p.bank = [] from List.ofFn_zero,List.nil_append]
  rfl

theorem init_ready : Ready (boot idx u k r).bank := by
  let p := Bus.start (by omega : 0 < k+1)
  exact ready_many p.bank p.pin _ (initForms idx u k r) rfl

theorem init_pin : rank ∘ (boot idx u k r).pin = initPin idx u k r := by
  let p := Bus.start (by omega : 0 < k+1)
  funext x
  change rank ((Bus.grow p.bank p.pin _ (initForms idx u k r)).atWire (address idx r x)) = _
  rw [row_tip,show rank ∘ p.pin = Fin.val from rfl,show p.bank.n = 0 from rfl,zero_add]
  rfl

def cost (d : ℕ) := 1+d*((1+d*(1+1))+1)

def transForms := table idx ∘ (address idx r).symm

theorem fixed (i : Fin ((r+r+1)*d)) : (transForms idx r i).cost = cost d := by
  apply existsCost
  intro _
  apply existsCost
  intro _
  rfl

end FccHP.Flat
