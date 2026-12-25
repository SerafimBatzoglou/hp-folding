module

public import FccHP.ValuationEncoded

/-! Self-delimiting fields with a suffix-preserving round trip. -/
@[expose] public section
namespace FccHP.Format
open Verifier Protect Valuation Threshold
variable {X Y : Type} {n t m : ℕ}

abbrev Data := List Bool

structure Field (X : Type) where
  write : X → Data
  read : Data → Option (X × Data)
  law : ∀ x tail, read (write x ++ tail) = some (x,tail)

def bit : Field Bool where
  write x := [x]
  read
    | [] => none
    | x::xs => some (x,xs)
  law _ _ := rfl

def unaries : ℕ → Data
  | 0 => [false]
  | k+1 => true::unaries k

def parseNat : Data → Option (ℕ × Data)
  | [] => none
  | false::xs => some (0,xs)
  | true::xs => (parseNat xs).map fun r => (r.1+1,r.2)

def unary : Field ℕ where
  write := unaries
  read := parseNat
  law x tail := by
    induction x with
    | zero => rfl
    | succ k ih => simp [unaries,parseNat,ih]

theorem length_nat (n : ℕ) : (unary.write n).length = n+1 := by
  change (unaries n).length = n+1
  induction n <;> simp [unaries, *]

namespace Field

def prod (A : Field X) (B : Field Y) : Field (X × Y) where
  write x := A.write x.1 ++ B.write x.2
  read xs := do
    let (x,ys) ← A.read xs
    let (y,zs) ← B.read ys
    return ((x,y),zs)
  law x tail := by simp [List.append_assoc,A.law,B.law]

def via (A : Field X) (f : Y → X) (g : X → Option Y) (p : ∀ y, g (f y) = some y) :
    Field Y where
  write y := A.write (f y)
  read xs := do
    let (x,ys) ← A.read xs
    let y ← g x
    return (y,ys)
  law y tail := by simp [A.law,p]

def equiv (A : Field X) (e : Y ≃ X) : Field Y :=
  A.via e (fun x => some (e.symm x)) (by simp)

end Field
end FccHP.Format
