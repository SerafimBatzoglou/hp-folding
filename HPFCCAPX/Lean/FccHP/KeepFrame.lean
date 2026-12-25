module

public import FccHP.KeepRun

/-! A scan expression writes the paired encoding of either input with a free suffix. -/
@[expose] public section
namespace FccHP.Keep
open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons stepsTo_trans stepsTo_cons_inv)
open Source (Device Symbol Config)
open Format (Data)
variable {D : Device} {i j n k m t : ℕ} {u v a : Data}

open Series Scan

variable {S : Type} (C : Context S)

def select (C : Context S) (b : Bool) (s : S) :=
  if b then C.a s else C.u s

theorem size (b : Bool) :
    Num C 0 (fun s => (select C b s).length) := by
  cases b
  · exact (lengths C).1
  exact (lengths C).2

theorem raw (b : Bool) : Series.Word C 0 50 (select C b) :=
  ⟨size C b,fun _ p => p.read b⟩

theorem frame (b : Bool) :
    Series.Word C 1 57 (fun s => pairBits (select C b s) []) := by
  constructor
  · exact (((const C 2).mul (size C b)).add (const C 1)).congr
      (fun s => (Layout.start_eq _).symm)
  intro i w
  have q := w.divConst (show 0 < 2 by decide)
  have h := (w.modConst (show 0 < 2 by decide)).eq (const C 0)
  have z := q.lt (size C b)
  exact (h.choose z (q.read b)).congr fun s => (Net.pair_cell (select C b s) _).symm

theorem framed {l b : ℕ} {w : S → Data} (t : Bool) (v : Series.Word C l b w) :
    Series.Word C (max 1 (l+1)) (max 57 (max b 52+1))
      (fun s => pairBits (select C t s) (w s)) :=
  ((frame C t).append v (by decide)).congr fun _ => by simp [pairBits]

theorem budget (p : Polynomial ℕ) :
    Num C 2 (fun s => p.eval (C.a s).length) := by
  obtain ⟨z,v,g⟩ := Layout.numeric true p
  exact ⟨z,v,fun _ _ _ => g _ _ _⟩

theorem prepare (b : Bool) (p : Polynomial ℕ) :
    Series.Word C 3 57 (fun s => packet (select C b s) (p.eval (C.a s).length) (C.a s)) :=
  framed C b ((Series.unary (budget C p) (by decide)).append (raw C true) (by decide))
end FccHP.Keep
