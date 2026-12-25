module

public import FccHP.PolyCostBit

/-! Produce a requested bit by evaluating the indicated power. The recurrence count is at most the requested bit position, including in the padding. -/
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

variable {w : ∀ s, Seven.Bits (m s)}

def eval (L : Level K) (x : L.F) (u : List L.F) (w : Seven.Bits M) (j : ℕ) :=
  idOf L (Tape.value x (Tape.reps u w j))

theorem digit (p : Ops src L) (a : Value src m)
    (b : Vec src L u) (h : Output src (fun s => List.ofFn (w s))) (d : Element src L x)
    (z : Value src i) (t : Value src l) (v : Value src j) :
    Value src (fun s => formula (idOf (L s) (x s))
      (eval (L s) (x s) (u s) (w s)) (i s) (l s) (j s)) := by
  have q := v.div z
  have e := evaluate (w := w) p a (q.sub (constant _ 1)) b h d
  have g := (q.eq (constant _ 0)).choose d e
  have y := PathCost.binary g (v.mod z)
  exact (v.lt ((t.add (constant _ 1)).mul z)).choose y (constant _ 0)

theorem write {f : ∀ s, Seven.Bits (n s)} (a : Value src n)
    (p : Column.Read src n (fun s j => (f s j).toNat)) :
    Output src (fun s => List.ofFn (f s)) := by
  have v := Issue.singleton (b := fun x : Batch.Items n => f x.1 x.2) p
  exact (Batch.each a (fun s j => [f s j]) v).congr fun _ => Issue.joinBits _

end FccHP.PolyCost
