module

public import FccHP.KeepSim

/-! Erase and refill a single separating cell. The blank head at a gap boundary is explicit. -/
@[expose] public section
namespace FccHP.Keep
open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons stepsTo_trans stepsTo_cons_inv)
open Source (Device Symbol Config)
open Format (Data)
variable {D : Device} {i j n k m t : ℕ} {u v a : Data}

def hole (l : Data) (n : ℕ) (r : Data) :=
  (buffered l (n+1) r).move .left

theorem hole_head (l : Data) (n : ℕ) (r : Data) : (hole l n r).head = none := by
  simp [hole,buffered,Tape.move_left_mk',List.replicate_succ]

theorem hole_write (l : Data) (n : ℕ) (r : Data) (b : Bool) :
    (hole l n r).write (some b) = buffered l n (b::r) := by
  simp [hole,buffered,Tape.move_left_mk',List.replicate_succ,tapeSymbols,ListBlank.cons_mk]

theorem erase_one (l : Data) (n : ℕ) (r : Data) (b : Bool) :
    (buffered l n (b::r)).write none = hole l n r := by
  rw [← hole_write]
  have h := hole_head l n r
  exact (show ((hole l n r).write (some b)).write none = (hole l n r).write none from rfl).trans
    (by rw [← h,Tape.write_self])
end FccHP.Keep
