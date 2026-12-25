module

public import FccHP.FormatFactor

/-! Read a coded direction with four natural-number lookups. -/
@[expose] public section
namespace FccHP.Scan
open Format StepCode Protect
variable {w : Word} {u a : Data} {i j k : ℕ}

def cell (a : Data) (j : ℕ) : ℕ := ((a[j]?).getD false).toNat

def index (a : Data) (j : ℕ) :=
  cell a (j*4) + 2*cell a (j*4+1) + 4*cell a (j*4+2) + 8*cell a (j*4+3)

theorem four_eq (f : Bits 4) :
    (four f).val = (f 0).toNat + 2*(f 1).toNat + 4*(f 2).toNat + 8*(f 3).toNat := by
  have h : ∀ x y z t : Bool, (four ![x,y,z,t]).val =
      x.toNat + 2*y.toNat + 4*z.toNat + 8*t.toNat := by decide
  have e : ![f 0,f 1,f 2,f 3] = f := by funext i; fin_cases i <;> rfl
  simpa only [e] using h (f 0) (f 1) (f 2) (f 3)

theorem read_cell {n : ℕ} (f : Bits n) (j : Fin n) :
    cell (List.ofFn f) j.val = (f j).toNat := by
  simp [cell]

theorem read_index (f : Bits (size w)) (j : Fin (w.length-1)) :
    index (List.ofFn f) j.val = (StepCode.parse w f j).val := by
  have e (x : Fin 4) :
      cell (List.ofFn f) (j.val*4+x.val) = (f (finProdFinEquiv (j,x))).toNat := by
    rw [Nat.mul_comm j.val 4,Nat.add_comm]
    exact read_cell f (finProdFinEquiv (j,x))
  rw [StepCode.parse,four_eq]
  exact congrArg (fun p : Fin 4 → ℕ => p 0 + 2*p 1 + 4*p 2 + 8*p 3) (funext e)

end FccHP.Scan
