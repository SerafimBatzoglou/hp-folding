module

public import FccHP.CorrectCostInverse

/-! Store an arbitrary field vector in the existing unary array format. Both reading and writing are uniform over the prime and dimension. -/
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

variable {u : ∀ s, Fin (n s) → F (t s)}

def array (v : Fin N → F K) :=
  Access.array (fun i => (order (prime K)).symm (v i))

theorem size (v : Fin N → F K) :
    (array v).length ≤ N * prime K := FieldTable.array_bound _

theorem readAt (v : Fin N → F K) (i : Fin N) :
    Access.get (array v) i.val = (v i).val := by
  have a := Access.read (fun j => (order (prime K)).symm (v j)) [] i
  rw [List.append_nil] at a
  exact a.trans (Unary.residue _ _)

structure Arr (src : S → Data) (u : ∀ s, Fin (n s) → F (t s)) : Prop where
  get : ∀ {X : Type} {r : X → Data} (g : X → S), Output r (fun x => src (g x)) →
    ∀ i : ∀ x, Fin (n (g x)), Value r (fun x => (i x).val) → Elem r (fun x => u (g x) (i x))

theorem Arr.pull (p : Arr src u) {r : X → Data} (g : X → S) (q : Output r (fun x => src (g x))) :
    Arr r (fun x => u (g x)) :=
  ⟨fun y h => p.get _ (GateTape.post q y h)⟩

theorem Arr.write (p : Arr src u) (a : Value src n) :
    Output src (fun s => array (u s)) := by
  refine Column.array a (fun s j => (order (prime (t s))).symm (u s j)) (row _ ?_)
  intro X r g q i b
  exact (p.get g q i b).val.congr fun _ => (Unary.residue _ _).symm

theorem read (p : Output src (fun s => array (u s))) : Arr src u :=
  ⟨fun g q _ b => Value.congr (GateTape.read (GateTape.post p g q) b)
    (fun _ => readAt _ _)⟩

theorem Arr.sum (p : Arr src u) (a : Value src n) (h : Value src t) :
    Elem src (fun s => ∑ i, u s i) := by
  have b := Unary.unarySum a (fun s i => (u s i).val) (fun g q i v => (p.get g q i v).val)
  refine Value.congr (b.mod (Unary.prime h)) ?_
  intro s
  dsimp only
  rw [← ZMod.val_natCast,Nat.cast_sum]
  simp only [ZMod.natCast_zmod_val]
end FccHP.CorrectCost
