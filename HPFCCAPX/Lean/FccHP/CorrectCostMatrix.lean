module

public import FccHP.CorrectCostArray

/-! Represent a list of linear equations by its right-hand sides and a row-major coefficient tape. The index equivalence agrees with the solver. -/
@[expose] public section
namespace FccHP.CorrectCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Protect ProbeCost
open Physical (Rows Holds holds every le)
variable {S X : Type} {src a b : S → Data} {i j k t n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {D E : Type} {bits : ℕ} {pos : 0 < bits} {d o : S → ℕ}
variable {P : Source.Problem} {A : Source.Algorithm P}

open Protect.Linear (Row)
variable {I : S → Type} {idx : ∀ s, Fin (n s) ≃ I s}
  {L : ∀ s, List (Row (F (t s)) (I s))} {A B : ∀ s, Row (F (t s)) (I s)}
  {x : ∀ s, I s → F (t s)}

structure Line (src : S → Data) (idx : ∀ s, Fin (n s) ≃ I s)
    (a : ∀ s, Row (F (t s)) (I s)) : Prop where
  rhs : Elem src (fun s => (a s).rhs)
  data : Arr src (fun s i => (a s).coeff (idx s i))

structure Table (src : S → Data) (idx : ∀ s, Fin (n s) ≃ I s)
    (L : ∀ s, List (Row (F (t s)) (I s))) : Prop where
  rows : Value src (fun s => (L s).length)
  get : ∀ {X : Type} {r : X → Data} (g : X → S), Output r (fun x => src (g x)) →
    ∀ i : ∀ x, Fin (L (g x)).length, Value r (fun x => (i x).val) →
      Line r (fun x => idx (g x)) (fun x => (L (g x)).get (i x))

theorem Line.pull (p : Line src idx A) {r : X → Data} (g : X → S)
    (q : Output r (fun x => src (g x))) :
    Line r (fun x => idx (g x)) (fun x => A (g x)) :=
  ⟨p.rhs.pull g q,p.data.pull g q⟩

theorem Line.congr (p : Line src idx A) (e : ∀ s, A s = B s) : Line src idx B :=
  (funext e) ▸ p

theorem Table.pull (p : Table src idx L) {r : X → Data} (g : X → S)
    (q : Output r (fun x => src (g x))) :
    Table r (fun x => idx (g x)) (fun x => L (g x)) :=
  ⟨reindex p.rows g q,fun y h => p.get _ (GateTape.post q y h)⟩

variable {J : Type}

def flat (e : Fin N ≃ J) (a : List (Row (F K) J)) (j : Fin (a.length * N)) :=
  let z := finProdFinEquiv.symm j
  (a.get z.1).coeff (e z.2)

def tape (e : Fin N ≃ J) (a : List (Row (F K) J)) :=
  Batch.pack 0 (array (fun i => (a.get i).rhs)) (array (flat e a))

def cap (t m n : ℕ) := 2 + 2*(m*prime t) + m*n*prime t

theorem fitTape (e : Fin N ≃ J) (a : List (Row (F K) J)) (h : a.length ≤ M) :
    (tape e a).length ≤ cap K M N := by
  have l := (size (fun i => (a.get i).rhs)).trans (Nat.mul_le_mul_right _ h)
  have w := (size (flat e a)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N h))
  rw [tape,Batch.packLen]
  unfold cap
  omega
end FccHP.CorrectCost
