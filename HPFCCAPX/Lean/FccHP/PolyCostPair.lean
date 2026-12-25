module

public import FccHP.PolyCostHorner

/-! The modulus generator stores a pair of coefficient lists. Each list length at round j is bounded by twice two to the power j. -/
@[expose] public section
namespace FccHP.PolyCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding Tower
open FieldTable (Ops idOf Element)
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ} {L : ∀ s, Level (k s)}
variable {x y : ∀ s, (L s).F} {u v : ∀ s, List (L s).F}

theorem lengths (E : Type) [Field E] (j : ℕ) :
    (Tape.pair E j).1.length ≤ 2*2^j ∧ (Tape.pair E j).2.length ≤ 2*2^j := by
  induction j with
  | zero => simp [Tape.pair]
  | succ j ih =>
    let a := Tape.pair E j
    have s := productSize a.1 a.1
    have t := productSize a.2 a.2
    have w := productSize a.1 a.2
    simp only [Tape.pair,sumLength,pow_succ]
    dsimp only [a] at s t w
    omega

def packed (L : Level K) (j : ℕ) :=
  Batch.pack 0 (data L (Tape.pair L.F j).1) (data L (Tape.pair L.F j).2)

theorem packedSize (L : Level K) (h : 2^N ≤ M) :
    (packed L N).length ≤ 3*bound (2*M) (FieldTable.size K)+2 := by
  have a := dataSize L _ ((lengths L.F N).1.trans (Nat.mul_le_mul_left _ h))
  have b := dataSize L _ ((lengths L.F N).2.trans (Nat.mul_le_mul_left _ h))
  have e (i : ℕ) : (unaries i).length = i+1 := Format.length_nat _
  simp only [packed,Batch.pack,List.length_append,e]
  omega

theorem parts (h : Output src (fun s => packed (L s) (j s))) :
    Vec src L (fun s => (Tape.pair (L s).F (j s)).1) ∧
    Vec src L (fun s => (Tape.pair (L s).F (j s)).2) :=
  (Batch.read (i := fun _ => 0)
    (a := fun s => data (L s) (Tape.pair (L s).F (j s)).1)
    (b := fun s => data (L s) (Tape.pair (L s).F (j s)).2) h).2

end FccHP.PolyCost
