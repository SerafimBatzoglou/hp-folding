module

public import FccHP.PhysicalGroup

/-! Include the spacer only between strands. A center strand begins after all outer strands and their final spacer when there are any. -/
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

variable {A : ∀ s, EdgeGroup bits (g s) (p s)}

theorem Group.address (a : Group src A) (u : 0 < bits) (b : Value src o) (w : Value src d)
    (i : ∀ s, Fin (g s)) (q : Value src (fun s => (i s).val))
    (j : ∀ s, Fin (p s)) (v : Value src (fun s => (j s).val)) :
    Value src (fun s => (A s).startAt u (o s) (d s) (i s,j s)) :=
  start _ (a.packetSizes u i q) (start _ (a.widths u) b w i q) (constant _ 0) j v

theorem sum_list (f : Fin N → D) (w : D → ℕ) :
    ((List.ofFn f).map w).sum = ∑ i, w (f i) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.map_cons,List.sum_cons,Fin.sum_univ_succ,ih]

theorem center (D : Family bits N M) (u : 0 < bits) :
    D.centerStart u = (∑ i, (seven bits u).sizeOfStrand (D.sides.strands u i)) +
      2*M * Family.gap bits N M := by
  let d := Family.gap bits N M
  have e : (2*M+(M+7*M)-1)*d = 2*M*d + (M+7*M-1)*d := by
    rw [← Nat.add_mul]
    congr 1
    omega
  simp only [Family.centerStart,Alphabet.sizeOfAssembly,List.map_append,List.sum_append,
    List.length_append,List.length_ofFn,Family.suffix,List.length_replicate,sum_list]
  change _ = (∑ i, (seven bits u).sizeOfStrand (D.outerList u i)) + 2*M*d
  rw [e]
  dsimp only [d]
  omega
end FccHP.Physical
