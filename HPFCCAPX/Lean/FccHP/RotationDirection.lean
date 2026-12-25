module

public import FccHP.RotationInverse

/-! One pair-input transducer per direction. Its first component is the original request, and its second is the completed table. -/
@[expose] public section
namespace FccHP.Rotation
open Port (endpoint Fast)
open Expander (Seed Powers)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {N D m n t i j q : ℕ} {S : Type} {C : Context S} {k b : ℕ} {V : Type} [DecidableEq V]

variable {M : ℕ} {X Y : S → ℕ}

theorem reverseCost (u : 0 < M) (v : 0 < D) (p : Num C 6 X) (r : Num C 6 Y) :
    Cost C 29 (fun s => reverse M D (C.a s) (X s) (Y s)) := by
  let L := fun s => get (C.a s) 0 * M
  have a := (root (const C 0)).mul (const C M)
  have i := index C L
  have x := i.divConst u
  have d := i.modConst u
  have e := queryCost v (x.widen (by decide)) (d.widen (by decide))
  have b := (e.1.eq (p.lift L)).mul (e.2.eq (r.lift L))
  exact ⟨a.sum (b.mul x),a.sum (b.mul d)⟩

def directed (forward : Bool) (M D : ℕ) :=
  if forward then query D else reverse M D

def answer (forward : Bool) (M D : ℕ) (x : Data × Data) :=
  let y := directed forward M D x.2 (get x.1 1) (get x.1 2)
  endpoint y.1 y.2

theorem runner (forward : Bool) (u : 0 < M) (v : 0 < D) :
    Nonempty (TM0ComputableInPolyTime Machine.pair id (answer forward M D)) := by
  have p := Port.field home 1
  have r := Port.field home 2
  have w : Cost home 29 (fun s => directed forward M D (home.a s)
      (get (home.u s) 1) (get (home.u s) 2)) := by
    cases forward
    · exact reverseCost u v p r
    have z := queryCost v p r
    exact ⟨z.1.widen (by decide),z.2.widen (by decide)⟩
  exact Series.machine ((Series.unary w.1 (by decide)).append
    ((Series.unary w.2 (by decide)).append (empty home) (by decide)) (by decide))
    (by decide) (by decide)

end FccHP.Rotation
