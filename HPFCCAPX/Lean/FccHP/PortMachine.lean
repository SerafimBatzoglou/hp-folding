module

public import FccHP.PortJob

/-! Compile both transformations of the equality query. Only the middle transducer depends on the expander. -/
@[expose] public section
namespace FccHP.Port
open GraphTape (encode)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {N v m n t i j r : ℕ} {S : Type} {C : Context S} {k b : ℕ} {V : Type} [DecidableEq V]

open Occurrence

theorem start : Nonempty (TM0ComputableInPolyTime Machine.pair Machine.pair prepare) := by
  have i := field home 0
  have v := ownerCost i
  have a := Series.unary (codeCost (codeCost v)) (by decide)
  have b := Series.unary (const home 1) (by decide)
  have c := Series.unary (codeCost (copiesCost v)) (by decide)
  have d := Series.unary (codeCost (seenCost v i)) (by decide)
  have e := Series.unary (codeCost (field home 1)) (by decide)
  have w := ((((((a.append b (by decide)).append c (by decide)).append d (by decide)).append e
    (by decide)).append (literal home false) (by decide)).append (Keep.raw home true) (by decide))
  obtain ⟨p⟩ := Series.machine (F := fun x => Machine.pair (prepare x))
    (w.congr (fun s => (encoded s.1.1 s.1.2).symm)) (by decide) (by decide)
  exact ⟨Keep.retype p id (fun _ => rfl) (fun _ => rfl)⟩

def finish (x : Data × Data) :=
  endpoint (Occurrence.select x.2 (get x.1 0 / 2) (get x.1 2)) (get x.1 3)

theorem endRun : Nonempty (TM0ComputableInPolyTime Machine.pair id finish) := by
  have v := (field home 0).divConst (by decide : 0 < 2)
  have i := Series.unary (selectCost v (field home 2)) (by decide)
  have d := Series.unary (field home 3) (by decide)
  exact Series.machine (i.append (d.append (empty home) (by decide)) (by decide))
    (by decide) (by decide)

def run (f : Data → Data) (x : Data × Data) := finish (echo f (prepare x).1,x.2)

theorem machine {f : Data → Data} (p : Fast f) :
    Nonempty (TM0ComputableInPolyTime Machine.pair id (run f)) := by
  obtain ⟨a⟩ := start
  obtain ⟨b⟩ := echo_fast p
  obtain ⟨c⟩ := Keep.left b
  obtain ⟨e⟩ := endRun
  exact ⟨(a.comp c).comp e⟩

end FccHP.Port
