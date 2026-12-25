module

public import FccHP.ProgramScalar

/-! Arithmetic operations on unary values returned by independently compiled machines. -/
@[expose] public section
namespace FccHP.Program
open Port (endpoint Fast)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k : S → ℕ} {N n m t : ℕ}

theorem Value.add (p : Value src i) (q : Value src j) :
    Value src (fun s => i s + j s) :=
  p.op q (· + ·) ((Port.field home 0).add (root (const home 0))) (by decide)

theorem Value.sub (p : Value src i) (q : Value src j) :
    Value src (fun s => i s - j s) :=
  p.op q (· - ·) ((Port.field home 0).sub (root (const home 0))) (by decide)

theorem Value.mul (p : Value src i) (q : Value src j) :
    Value src (fun s => i s * j s) :=
  p.op q (· * ·) ((Port.field home 0).mul (root (const home 0))) (by decide)

theorem Value.div (p : Value src i) (q : Value src j) :
    Value src (fun s => i s / j s) :=
  p.op q (· / ·) (GraphRow.division (Port.field home 0) (root (const home 0))) (by decide)

theorem Value.mod (p : Value src i) (q : Value src j) :
    Value src (fun s => i s % j s) :=
  (p.sub (q.mul (p.div q))).congr (fun _ => Nat.mod_eq_sub_mul_div.symm)

theorem Value.lt (p : Value src i) (q : Value src j) :
    Value src (fun s => flag (i s < j s)) :=
  p.op q (fun x y => flag (x < y)) ((Port.field home 0).lt (root (const home 0))) (by decide)

theorem Value.eq (p : Value src i) (q : Value src j) :
    Value src (fun s => flag (i s = j s)) :=
  p.op q (fun x y => flag (x = y)) ((Port.field home 0).eq (root (const home 0))) (by decide)

theorem Value.choose {H : S → Prop} [DecidablePred H] (p : Value src (fun s => flag (H s)))
    (q : Value src i) (r : Value src j) :
    Value src (fun s => if H s then i s else j s) :=
  ((p.mul q).add (((constant src 1).sub p).mul r)).congr fun s => by
    by_cases h : H s <;> simp [flag,h]

end FccHP.Program
