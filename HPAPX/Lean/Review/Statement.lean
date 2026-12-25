import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Computability.Encoding
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Order.Hom.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Standalone specification. Only Mathlib and Lean are imported here.
    In an HP word, 1 denotes H and 0 denotes P. -/

namespace HPReview

abbrev Bits := List (Fin 2)
abbrev Site := ℤ × ℤ × ℤ
abbrev Request := {r : ℚ // 1 < r}

def distance (u v : Site) : ℕ :=
  (v.1 - u.1).natAbs + (v.2.1 - u.2.1).natAbs + (v.2.2 - u.2.2).natAbs

structure Walk (n : ℕ) where
  site : Fin n → Site
  distinct : Function.Injective site
  unit : ∀ i j, i.val + 1 = j.val → distance (site i) (site j) = 1

def contacts (w : Bits) (p : Walk w.length) : ℕ :=
  ∑ i : Fin w.length, if w.get i = 1 then
    (Finset.univ.filter fun j : Fin w.length =>
      w.get j = 1 ∧ i.val + 1 < j.val ∧ distance (p.site i) (p.site j) = 1).card
    else 0

/-- Direction codes in order +x, −x, +y, −y, +z, −z. -/
def direction (d : Site) : Bits :=
  if d = (1,0,0) then [0,0,0] else if d = (-1,0,0) then [0,0,1] else
  if d = (0,1,0) then [0,1,0] else if d = (0,-1,0) then [0,1,1] else
  if d = (0,0,1) then [1,0,0] else [1,0,1]

def describe {n : ℕ} (p : Walk n) : Bits :=
  (List.ofFn fun i : Fin (n-1) =>
    p.site ⟨i.val+1, by omega⟩ - p.site ⟨i.val, by omega⟩).flatMap direction

abbrev Tape := List Bool
def tape (w : Bits) : Tape := w.map (fun b => b == 1)
def pair (a b : Tape) : Tape := (a.flatMap fun t => [true,t]) ++ [false] ++ b
def ask (x : Request) : Tape :=
  pair (Computability.encodeNat x.val.num.toNat) (Computability.encodeNat x.val.den)

open Turing Turing.TM0

/-- One deterministic transition function with finite support. The tape uses
    none as blank. Require the entire output at halt, starting under the head. -/
def computesWithin {U : Type} (src dst : U → Tape) (cost : ℕ → ℕ → Prop) : Prop :=
  ∃ (Q : Type) (start : Q),
    letI : Inhabited Q := ⟨start⟩
    ∃ (M : Machine (Option Bool) Q) (states : Finset Q),
    Supports M (↑states) ∧
    ∀ a, ∃ (q : Q) (t : ℕ), cost (src a).length t ∧
      let out : Cfg (Option Bool) Q := ⟨q, Turing.Tape.mk₁ ((dst a).map some)⟩
      (fun s : Option (Cfg (Option Bool) Q) => s.bind (step M))^[t]
        (some (init ((src a).map some))) = some out ∧ step M out = none

def poly {U : Type} (src dst : U → Tape) : Prop :=
  ∃ P : Polynomial ℕ, computesWithin src dst (fun n t => t ≤ P.eval n)

def computable {U : Type} (src dst : U → Tape) : Prop :=
  computesWithin src dst (fun _ _ => True)

/-- The encoded target is precisely the set of descriptions of free walks.
    Its polynomial objective agrees on every representative of each description. -/
def targetVerified : Prop :=
  (∀ w : Bits, Nonempty (Walk w.length)) ∧
  (∀ (w : Bits) (f : Walk w.length), (describe f).length = 3 * (w.length-1)) ∧
  ∃ (ok : Bits → Bits → Bool) (score : Bits → Bits → ℕ),
    (∀ w y, ok w y = true ↔ ∃ p : Walk w.length, describe p = y) ∧
    (∀ w (p : Walk w.length), score w (describe p) = contacts w p) ∧
    poly (fun z : Bits × Bits => pair (tape z.1) (tape z.2))
      (fun z => [ok z.1 z.2]) ∧
    poly (fun z : {z : Bits × Bits // ok z.1 z.2 = true} =>
      pair (tape z.val.1) (tape z.val.2))
      (fun z => Computability.encodeNat (score z.val.1 z.val.2))

structure Source where
  valid : Bits → Prop
  accepts : Bits → Bits → Bool
  value : Bits → Bits → ℕ
  maximize : Bool

abbrev Input (S : Source) := {w : Bits // S.valid w}
def instanceTape (S : Source) (a : Input S) := tape a.val
def queryTape (S : Source) (z : Input S × Bits) := pair (tape z.1.val) (tape z.2)

def inAPX (S : Source) : Prop :=
  (∃ P : Polynomial ℕ, ∀ (a : Input S) y, S.accepts a.val y = true →
      y.length ≤ P.eval a.val.length) ∧
  poly (queryTape S) (fun z => [S.accepts z.1.val z.2]) ∧
  poly (fun z : {z : Input S × Bits // S.accepts z.1.val z.2 = true} => queryTape S z.val)
    (fun z => Computability.encodeNat (S.value z.val.1.val z.val.2)) ∧
  ∃ (A : ℕ) (seed : Input S → Bits), 0 < A ∧
    poly (instanceTape S) (fun a => tape (seed a)) ∧
    ∀ a, S.accepts a.val (seed a) = true ∧
      ∀ z, S.accepts a.val z = true →
        if S.maximize then S.value a.val z ≤ A * S.value a.val (seed a)
        else S.value a.val (seed a) ≤ A * S.value a.val z

/-- A single invertible ratio map and one pair of algorithms per source.
    Compare with all walks and all source solutions, also at zero. -/
def hard : Prop :=
  ∀ S : Source, inAPX S →
  ∃ (c : Request ≃o Request) (word : Request → Input S → Bits)
      (answer : Request → Input S → Bits → Bits),
    computable ask (fun r => ask (c r)) ∧
    computable ask (fun r => ask (c.symm r)) ∧
    computable (fun z : Request × Input S => pair (ask z.1) (instanceTape S z.2))
      (fun z => tape (word z.1 z.2)) ∧
    computable (fun z : Request × Input S × Bits => pair (ask z.1) (queryTape S z.2))
      (fun z => tape (answer z.1 z.2.1 z.2.2)) ∧
    ∀ r, poly (instanceTape S) (fun a => tape (word r a)) ∧
      poly (queryTape S) (fun z => tape (answer r z.1 z.2)) ∧
      ∀ a, let w := word r a
           ∀ p : Walk w.length, let y := answer r a (describe p)
             S.accepts a.val y = true ∧
             ((∀ q : Walk w.length, (contacts w q : ℚ) ≤ (c r).val * contacts w p) →
               ∀ z, S.accepts a.val z = true →
                 if S.maximize then (S.value a.val z : ℚ) ≤ r.val * S.value a.val y
                 else (S.value a.val y : ℚ) ≤ r.val * S.value a.val z)

end HPReview
