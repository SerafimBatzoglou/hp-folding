module

public import FccHP.SourceSymbol

/-! Initialize all cell indicators for the paired input in one shared circuit. -/
@[expose] public section
namespace FccHP.Source
open Turing TM0 NPComplete.CookLevin
open Format (Data)
variable {u a : Data} {m n t k : ℕ} {X Y : Type}

open Verifier Protect

variable {D : Device} {r d : ℕ} (idx : Cell D ≃ Fin d)

def first (u : Data) (k : ℕ) (x : Pins D r) : Form (Fin (k+1)) :=
  loadAt u k (offset r x.1) (fun s => decide ((initState D,s) = x.2))

theorem first_eq (w : Bits (k+1)) (u : Data) (x : Pins D r) :
    (first u k x).value w = litRow (seed D r (pairBits u (unpack w))) x := by
  rw [first,loadAt_eq]
  rfl

theorem first_size (k : ℕ) (u : Data) (x : Pins D r) : (first u k x).cost ≤ 2*(k+1)+2 := by
  simp only [first,loadAt]
  split_ifs
  · rw [Form.cost]; omega
  · rw [Form.cost]; omega
  exact ask_size _ _ _

def boot (u : Data) (k r : ℕ) : Bus (k+1) (Pins D r) :=
  (Bus.start (by omega : 0 < k+1)).layer (address idx r) (first u k)

theorem boot_eq (w : Bits (k+1)) (u : Data) (r : ℕ) :
    tracksBits (boot idx u k r) w (seed D r (pairBits u (unpack w))) := by
  funext x
  rw [boot,Bus.layer_eq,Bus.start_read,first_eq]

def startCost (r d k : ℕ) := (r+r+1)*d*(2*(k+1)+2)

theorem boot_size (u : Data) (k r : ℕ) :
    (boot idx u k r).bank.n ≤ startCost r d k := by
  have h := Bus.layer_bound (Bus.start (by omega : 0 < k+1)) (address idx r) (first u k)
    (first_size k u)
  simpa only [show (Bus.start (by omega : 0 < k+1)).bank.n = 0 from rfl,
    zero_add,boot,startCost] using h

end FccHP.Source
