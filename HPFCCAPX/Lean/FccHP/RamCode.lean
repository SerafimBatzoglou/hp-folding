module

public import FccHP.RamFrame

/-! Structural translation of bounded sums to a scan-free register program. -/
@[expose] public section
namespace FccHP.Machine
open Scan Format NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i n : ℕ} {σ τ υ : Store} {e ρ : Env} {x y : Term}

def width : Term → ℕ
  | .num _ | .reg _ | .len _ => 0
  | .bit _ z => width z
  | .op _ l d => max (width l) (width d+1)
  | .loop _ l d => max (width l) (width d)+2

def binary (l d : Expr) : Op → Expr
  | .add => .add l d
  | .sub => .sub l d
  | .mul => .mul l d
  | .lt => .lt l d
  | .eq => .eq l d
  | .both => .mul (.eq l (.const 1)) (.eq d (.const 1))
  | .either => .lt (.const 0) (.add (.eq l (.const 1)) (.eq d (.const 1)))

def fetch (t : Bool) (r : ℕ) : Program :=
  let ok := Expr.lt (.reg r) (.reg (lengthReg t))
  let offset := Expr.mul (.reg r) ok
  .ifNZ ok (.assign r (.regInd (.add (.reg (base t)) offset))) (.assign r (.const 0))

def accumulate (r : ℕ) : Program :=
  .seq (.assign r (.add (.reg r) (.reg (r+2))))
    (.assign (r+1) (.add (.reg (r+1)) (.const 1)))

def start (r : ℕ) : Program :=
  .seq (.assign r (.const 0)) (.assign (r+1) (.const 0))

def repeatSum (r : ℕ) (p : Program) : Program :=
  .seq (start r) (.forN (.reg (r+2)) (.seq p (accumulate r)))

def compile (ρ : Env) (r : ℕ) : Term → Program
  | .num v => .assign r (.const v)
  | .reg j => .assign r (.reg (ρ j))
  | .len t => .assign r (.reg (lengthReg t))
  | .bit t z => .seq (compile ρ r z) (fetch t r)
  | .op o l d => .seq (compile ρ r l) (.seq (compile ρ (r+1) d)
      (.assign r (binary (.reg r) (.reg (r+1)) o)))
  | .loop j l d => .seq (compile ρ (r+2) l)
      (repeatSum r (compile (Function.update ρ j (r+1)) (r+2) d))

theorem scan_free (ρ : Env) (r : ℕ) (z : Term) : ScanFree (compile ρ r z) := by
  induction z generalizing ρ r <;>
    simp [compile,ScanFree,fetch,repeatSum,start,accumulate, *]

theorem space : 6 + width Scan.Program.verifier < 100 := by decide

structure Run (B r : ℕ) (σ : Store) (p : Program) (v : ℕ) : Prop where
  bounded : ProgramBoundedIn B σ p
  frame : Frame r σ (p.eval σ)
  value : p.eval σ r = v

def Compiles (z : Term) : Prop :=
  ∀ {u a B r ρ e σ}, Loaded u a B σ → Local r ρ e σ → 6 ≤ r →
    r + width z < 100 → z.charge u a e ≤ B →
    Run B r σ (compile ρ r z) (z.eval u a e)

end FccHP.Machine
