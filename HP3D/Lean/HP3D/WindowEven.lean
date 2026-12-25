module

public import HP3D.WindowIsolated

/-! Even runs of length two or four. All tests are aligned at the last position of the run. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Local
open Scan

open Scene Lower.Patch
namespace Mask
open Expr

namespace Even
open EvenRun (Code Kind)
def beginAt (b : Bool) (x : Expr) :=
  if b then back (back (back x)) else back x

def span (b : Bool) (x : Expr) :=
  let t := both x (back x)
  if b then both t (back (back t)) else t

def cat : Kind → ℕ
  | .safe | .head => 0
  | .free => 1
  | .bypassed | .lifted => 2

def source (b : Bool) (k : ℕ) (inner : Bool) :=
  let a := if k = 0 then f else if k = 1 then inv f else back f
  both (span b d) (both (beginAt b a) (eqBit inner (step d)))

def num : Kind → ℕ
  | .safe => 0
  | .head => 1
  | .free => 2
  | .bypassed => 3
  | .lifted => 4

def test : ℕ → Expr
  | 0 => safe
  | 1 => f
  | 2 => back vacant
  | 3 => back u
  | _ => back f

def dest (b : Bool) (k : ℕ) (inner : Bool) :=
  let endpoint := if inner then both one (inv (step m))
    else inv (both (step one) (both (beginAt b (back d)) (span b d)))
  let t := both (span b m) (both safe (both (beginAt b (test k)) endpoint))
  if b = false ∧ k = 4 ∧ inner = false then both t (inv (back d)) else t

theorem source_eq (c : Code) :
    (source c.1 (cat c.2.1) c.2.2).input = EvenRun.source c := by
  obtain ⟨b,k,j⟩ := c
  cases b <;> cases k <;> cases j <;> rfl

theorem dest_eq (c : Code) :
    (dest c.1 (num c.2.1) c.2.2).input = EvenRun.dest c := by
  obtain ⟨b,k,j⟩ := c
  cases b <;> cases k <;> cases j <;> rfl

def src (c : Code) := 158+16*c.1.toNat+2*cat c.2.1+c.2.2.toNat
def dst (c : Code) := 164+16*c.1.toNat+2*num c.2.1+c.2.2.toNat

def view (n : ℕ) : View :=
  let b := decide (174 ≤ n)
  let k := (n-158)%16/2
  let inner := decide (n%2=1)
  ⟨if k < 3 then source b k inner else dest b (k-3) inner,5⟩

end Even

end Mask
end Local
end
end HP3D.Profile
