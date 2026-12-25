module

public import FccHP.PhysicalGraph

/-! Testing the decoded witness against its own threshold circuit. Only the computation of the recovered bits is required. -/
@[expose] public section
namespace FccHP.Physical
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Seven Alphabet ProbeCost
variable {S X : Type} {src a b : S → Data} {i j k n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {D E : Type} {bits : ℕ} {pos : 0 < bits} {d o : S → ℕ}
variable {P : Source.Problem} {A : Source.Algorithm P}

open Protect
variable {C : ∀ s, Verifier.Circuit (n s) (m s)} {r : ∀ s, Protect.Bits (length (n s))}

def Correction : Prop :=
  ∀ {S : Type} {src : S → Data} {n : S → ℕ}, Value src n →
    ∀ r : ∀ s, Protect.Bits (length (n s)), Output src (fun s => List.ofFn (r s)) →
    Output src (fun s => List.ofFn (receive (n s) (r s)))

theorem validate (a : RuleCost.Plan src C)
    (b : Output src (fun s => List.ofFn (receive (n s) (r s)))) :
    Output src (fun s => RecoverCost.data (recoverValid (C s).accept (r s))) := by
  have h := Evaluate.accepts (w := fun s => receive (n s) (r s)) a b
  have g := (WordPrint.literal src [true]).append b
  refine (RecoverCost.choose (h.eq (constant _ 1)) g (WordPrint.literal src [false])).congr ?_
  intro s
  change (if ((C s).accept (receive (n s) (r s))).toNat = 1 then _ else _) =
    RecoverCost.data (if (C s).accept (receive (n s) (r s)) then some (receive (n s) (r s)) else none)
  cases (C s).accept (receive (n s) (r s)) <;> rfl

variable {z : S → Input} {y : ∀ s, Protect.Bits (length (z s).t)}

theorem verify (v : 1 < R) (i : ℕ) (a : Output src (fun s => (z s).pack)) (c : Correction)
    (b : Output src (fun s => List.ofFn (y s))) :
    Output src (fun s => RecoverCost.data (recoverValid (CompareCost.query R i (z s)).accept (y s))) := by
  have p := GateTape.plan (fun s => CompareCost.query R i (z s))
    (GateTape.post (CompareCost.packet v i) z a)
  exact validate (r := y) p (c p.inputs y b)
end FccHP.Physical
