import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Group.Prod
import NPComplete.CookLevin.Classes
import NPComplete.BitEncoding

/-! Trusted question for Comparator. This file has no dependency on the folding library.
The only shared infrastructure is mathematics, bit encoding and single-tape machines. -/
namespace FCCSpec
open NPComplete.CookLevin

abbrev Bits := List Bool
abbrev Site := ℤ × ℤ × ℤ
abbrev Positions (w : Bits) := Fin w.length → Site

def norm2 (v : Site) := v.1^2 + v.2.1^2 + v.2.2^2

/-- Integer triples with even sum. There are no conditions on either endpoint. -/
def Legal (w : Bits) (p : Positions w) : Prop :=
  Function.Injective p ∧ (∀ i, ((p i).1 + (p i).2.1 + (p i).2.2) % 2 = 0) ∧
  ∀ i j, i.val + 1 = j.val → norm2 (p j - p i) = 2

/-- A single bit per letter. True is H. Use only pairs in increasing order with a gap. -/
def contacts (w : Bits) (p : Positions w) : ℕ :=
  (Finset.univ.filter (fun ij : Fin w.length × Fin w.length =>
    w.get ij.1 = true ∧ w.get ij.2 = true ∧ ij.1.val + 1 < ij.2.val ∧
    norm2 (p ij.2 - p ij.1) = 2)).card

/-- Four little-endian bits per bond. The high two select the zero coordinate,
the low two select signs. Reserved blocks give zero, impossible on a legal walk. -/
def direction (n : ℕ) : Site :=
  let s : ℤ := if n % 4 < 2 then 1 else -1
  let t : ℤ := if n % 2 = 0 then 1 else -1
  if n < 4 then (s,t,0) else if n < 8 then (s,0,t) else if n < 12 then (0,s,t) else (0,0,0)

def block (a : Bits) (i : ℕ) :=
  let d := fun j => ((a[4*i+j]?).getD false).toNat
  d 0 + 2*d 1 + 4*d 2 + 8*d 3

def Represents (w a : Bits) (p : Positions w) : Prop :=
  a.length = (w.length-1)*4 ∧ ∀ i j, i.val+1 = j.val →
    p j - p i = direction (block a i.val)

def pair (x : Bits × Bits) := pairBits x.1 x.2

def sourceCode : Option ℕ → Bits
  | none => [false]
  | some n => true :: List.ofFn (fun j : Fin (Nat.log 2 n + 1) =>
      decide (2^j.val ≤ n % 2^(j.val+1)))

def scoreCode (v : Option ℕ) : Bits :=
  NPComplete.BitEncoding.encodeNat ((match v with | none => 0 | some k => k+1) + 1)

/-- Demand both directions for each *particular* certificate, including rejection. -/
def Target : Prop :=
  (∀ w, ∃ p, Legal w p) ∧
  (∀ w p, Legal w p → ∃ a, Represents w a p) ∧
  ∃ test : Bits × Bits → Option ℕ,
    Nonempty (TM0ComputableInPolyTime pair scoreCode test) ∧
    InP pair (fun x => ∃ k, test x = some k) ∧
    (∀ w a k, test (w,a) = some k ↔
      ∃ p, Legal w p ∧ Represents w a p ∧ contacts w p = k) ∧
    ∀ w a k, test (w,a) = some k → a.length ≤ 4*w.length ∧ k ≤ 6*w.length

def name (x : ℕ × ℕ) (r : ℚ) := 1 < r ∧ 0 < x.2 ∧ (x.1 : ℚ) / x.2 = r-1

def Factors (h g : ℚ → ℚ) : Prop :=
  (∃ u v : ℕ × ℕ → ℕ × ℕ, Primrec u ∧ Primrec v ∧
    ∀ x r, name x r → name (u x) (h r) ∧ name (v x) (g r)) ∧
  ∀ r, 1 < r → 1 < h r ∧ 1 < g r ∧ g (h r) = r ∧ h (g r) = r ∧
    ∀ s, r < s → h r < h s

abbrev Objective := Bits × Bits → Option ℕ

def Good (maximize : Bool) (value : Objective) (x y : Bits) (r : ℚ) : Prop :=
  ∃ v, value (x,y) = some v ∧ ∀ z t, value (x,z) = some t →
    if maximize then (t : ℚ) ≤ r*v else (v : ℚ) ≤ r*t

/-- One explicit binary word and one reverse map per fixed rational precision.
The quality guarantee compares arbitrary returned walks with every competing walk. -/
def Reduction (domain : Bits → Prop) (maximize : Bool) (value : Objective) : Prop :=
  ∃ h g, Factors h g ∧ ∀ r, 1 < r →
    ∃ (word : Bits → Bits) (recover : Bits × Bits → Bits) (m n : Polynomial ℕ),
      Nonempty (TM0ComputableInPolyTime id id word) ∧
      Nonempty (TM0ComputableInPolyTime pair id recover) ∧
      ∀ x, domain x →
        (word x).length ≤ m.eval x.length ∧
        (∀ a, (recover (x,a)).length ≤ n.eval x.length ∧ ∃ v, value (x,recover (x,a)) = some v) ∧
        ∀ p, Legal (word x) p → ∀ a, Represents (word x) a p →
          (∀ q, Legal (word x) q → (contacts (word x) q : ℚ) ≤ h r * contacts (word x) p) →
          Good maximize value x (recover (x,a)) r

def Hardness : Prop :=
  ∀ (domain : Bits → Prop) (maximize : Bool) (value : Objective),
    InP id domain →
    ∀ size : Polynomial ℕ, (∀ x, domain x → ∀ y v, value (x,y) = some v →
      y.length ≤ size.eval x.length) →
    Nonempty (TM0ComputableInPolyTime pair sourceCode value) →
    ∀ baseline : Bits → Bits, Nonempty (TM0ComputableInPolyTime id id baseline) →
    ∀ b : ℕ, 2 ≤ b → (∀ x, domain x → Good maximize value x (baseline x) b) →
    Reduction domain maximize value

def Claim := Target ∧ Hardness

end FCCSpec
