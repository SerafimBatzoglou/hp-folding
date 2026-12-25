module

public import FccHP.RotationGrow

/-! Compile the entire arithmetic for one lifted row with a uniform scratch bound. -/
@[expose] public section
namespace FccHP.Rotation
open Port (endpoint Fast)
open Expander (Seed Powers)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {N D m n t i j q : ℕ} {S : Type} {C : Context S} {k b : ℕ} {V : Type} [DecidableEq V]

variable {X Y : S → ℕ}

theorem lookupCost (D : ℕ) (p : Num C k X) (r : Num C b Y) :
    Cost C (max (max (k+2) b) 2+4) (fun s => lookup D (C.a s) (X s) (Y s)) := by
  have z := ((r.add ((const C D).mul p)).add (const C 1)).mul (const C 2)
  exact ⟨(root z).widen (by omega),(root (z.add (const C 1))).widen (by omega)⟩

def lifted (H : Seed q) (a : Data) (i : ℕ) :=
  grow H a (i / (q^4)) (i % (q^4))

theorem cost (hq : 0 < q) (H : Seed q) (i : Num C 0 X) :
    Cost C 26 (fun s => lifted H (C.a s) (X s)) := by
  have A : 0 < q^8 := by positivity
  have B : 0 < q^4 := by positivity
  have E : 0 < q*q := by positivity
  have x := i.divConst B
  have d := i.modConst B
  have y := seedCost H (x.modConst A) (d.divConst E)
  have l := lookupCost (q^4) (x.divConst A) (y.1.divConst B)
  have r := lookupCost (q^4) l.1 (y.1.modConst B)
  have z := seedCost H (r.2.add ((const _ (q^4)).mul l.2)) (d.modConst E)
  exact ⟨(z.1.add ((const _ (q^8)).mul r.1)).widen (by decide),
    (z.2.add ((const _ (q*q)).mul y.2)).widen (by decide)⟩

end FccHP.Rotation
