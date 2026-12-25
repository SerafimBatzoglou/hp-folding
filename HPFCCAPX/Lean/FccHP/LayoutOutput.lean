module

public import FccHP.LayoutPin

/-! Unary pin fields are exact arithmetic functions of the dimension header and fixed alphabet. -/
@[expose] public section
namespace FccHP.Layout
open Source Verifier Protect NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {d r k n m t : ℕ} {X Y : Type}

variable {P : Source.Problem} (A : Algorithm P)

def pin (d t n m j : ℕ) := t+n-((m-j)*(1+d*(1+1))+1)

theorem pin_eq (u : Data) (j : Fin ((A.input u).m+1)) :
    rank ((A.bus u).pin j) =
      pin A.alphabet (A.input u).t (A.input u).n (A.input u).m j.val := by
  have h : rank ((A.bus u).pin j) + 1 +
      ((A.input u).m-j.val)*(1+A.alphabet*(1+1)) = (A.input u).t+(A.input u).n :=
    output_pin A.index u (A.cap u) (limit u (A.cap u))
      (A.evaluator.time.eval (limit u (A.cap u))) j
  unfold pin
  omega

theorem accept (u : Data) :
    let x := A.input u
    (Format.wire x.t x.n).write x.obj.circuit.out =
      Format.unaries (pin A.alphabet x.t x.n x.m 0) := by
  exact congrArg Format.unaries (pin_eq A u 0)

theorem value (u : Data) (j : Fin (A.input u).m) :
    let x := A.input u
    (Format.wire x.t x.n).write (x.obj.bits j) =
      Format.unaries (pin A.alphabet x.t x.n x.m (j.val+1)) := by
  exact congrArg Format.unaries (pin_eq A u j.succ)

end FccHP.Layout
