module

public import FccHP.PhysicalGroups

/-! Addresses of all packets in the center and side arrays of the actual single word. -/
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

variable {D₀ : ∀ s, Family bits (p s) (g s)}

open Family (gap)
theorem Roster.center (a : Roster src D₀) (u : 0 < bits) :
    Value src (fun s => (D₀ s).centerStart u) :=
  ((tally a.sides.edges (a.sides.widths u)).add
    (a.sides.edges.mul (WordPrint.spacingCost bits a.packets a.edges))).congr
      fun _ => (Physical.center _ _).symm

theorem Roster.addr (a : Roster src D₀) (u : 0 < bits)
    (i : ∀ s, Inner (g s) (p s)) (q : Value src (fun s => (i s).1.val))
    (v : Value src (fun s => (i s).2.val)) :
    Value src (fun s => (D₀ s).middle.startAt u ((D₀ s).centerStart u)
      (gap bits (p s) (g s)) (i s)) :=
  a.middle.address u (a.center u) (WordPrint.spacingCost bits a.packets a.edges)
    (fun s => (i s).1) q (fun s => (i s).2) v

theorem Roster.sideAddr (a : Roster src D₀) (u : 0 < bits)
    (i : ∀ s, Side (g s) (p s)) (q : Value src (fun s => (i s).1.val))
    (v : Value src (fun s => (i s).2.val)) :
    Value src (fun s => (D₀ s).sides.startAt u 0 (gap bits (p s) (g s)) (i s)) :=
  a.sides.address u (constant _ 0) (WordPrint.spacingCost bits a.packets a.edges)
    (fun s => (i s).1) q (fun s => (i s).2) v
end FccHP.Physical
