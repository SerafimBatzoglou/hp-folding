module

public import FccHP.ProbeCostSum

/-! Recover each of the six signed displacement counters from the given binary certificate. -/
@[expose] public section
namespace FccHP.ProbeCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Seven Alphabet
variable {S X : Type} {src a b : S → Data} {i j k n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {P : Source.Problem} {A : Source.Algorithm P}

theorem index (u : Output src a) (q : Value src i) :
    Value src (fun s => Scan.index (a s) (i s)) := by
  have r := q.mul (constant _ 4)
  have z := fun j => GateTape.atBit u (r.add (constant _ j))
  exact (((GateTape.atBit u r).add ((constant _ 2).mul (z 1))).add
    ((constant _ 4).mul (z 2))).add ((constant _ 8).mul (z 3))

theorem hit (d : Fin 6) (q : Value src i) :
    Value src (fun s => Scan.hit d (i s)) := by
  have z := fun j => q.eq (constant _ (Scan.codes d j))
  let y := constant src 1
  refine ((z 0).choose y ((z 1).choose y ((z 2).choose y (z 3)))).congr ?_
  intro s
  unfold Scan.hit flag
  split_ifs <;> grind

theorem counter (u : Output src a) (p : Value src i) (q : Value src n) (d : Fin 6) :
    Value src (fun s => Scan.counts (a s) (i s) (n s) d) := by
  let f := fun s (j : Fin (n s)) => Scan.hit d (Scan.index (a s) (i s+j.val))
  have r : Read src n f := by
    refine row f ?_
    intro X z g h j v
    exact hit d (index (GateTape.post u g h) ((reindex p g h).add v))
  exact (tally q r).congr fun s =>
    Fin.sum_univ_eq_sum_range (fun j => Scan.hit d (Scan.index (a s) (i s+j))) (n s)
end FccHP.ProbeCost
