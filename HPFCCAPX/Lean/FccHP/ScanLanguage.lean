module

public import FccHP.ScanCheck

/-! A fixed syntax of arithmetic expressions, indexed bit reads and bounded sums. -/
@[expose] public section
namespace FccHP.Scan
open Format StepCode Protect
variable {w : Word} {u a : Data} {i j k : ℕ}

def flag (p : Prop) [Decidable p] := if p then 1 else (0:ℕ)

inductive Op where
  | add | sub | mul | lt | eq | both | either

def Op.apply : Op → ℕ → ℕ → ℕ
  | .add, x, y => x+y
  | .sub, x, y => x-y
  | .mul, x, y => x*y
  | .lt, x, y => flag (x < y)
  | .eq, x, y => flag (x = y)
  | .both, x, y => flag (x = 1 ∧ y = 1)
  | .either, x, y => flag (x = 1 ∨ y = 1)

inductive Term where
  | num (v : ℕ)
  | reg (r : ℕ)
  | len (tape : Bool)
  | bit (tape : Bool) (address : Term)
  | op (o : Op) (x y : Term)
  | loop (r : ℕ) (bound body : Term)

abbrev Env := ℕ → ℕ

namespace Term

def eval (u a : Data) (e : Env) : Term → ℕ
  | .num v => v
  | .reg r => e r
  | .len t => (if t then a else u).length
  | .bit t x => cell (if t then a else u) (x.eval u a e)
  | .op o x y => o.apply (x.eval u a e) (y.eval u a e)
  | .loop r x y => ∑ i : Fin (x.eval u a e), y.eval u a (Function.update e r i.val)

/-- One charge per evaluation plus the size of its result in unary. A loop also
    pays for each iteration and bounds every partial sum by its total. -/
def charge (u a : Data) (e : Env) (z : Term) : ℕ :=
  1 + z.eval u a e + match z with
  | .num _ | .reg _ | .len _ => 0
  | .bit _ x => x.charge u a e
  | .op _ x y => x.charge u a e + y.charge u a e
  | .loop r x y => x.charge u a e +
      ∑ i : Fin (x.eval u a e), (1 + z.eval u a e + y.charge u a (Function.update e r i.val))

theorem val_le (u a : Data) (e : Env) (z : Term) : z.eval u a e ≤ z.charge u a e := by
  rw [charge.eq_def]
  exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

end Term

end FccHP.Scan
