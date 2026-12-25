module

public import FccHP.FieldTableInternal

/-! Length-prefixed unary coefficient tapes. A zero coefficient is present even when it occurs at the end. -/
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

def body (L : Level K) (u : List L.F) := u.flatMap (fun x => unaries (idOf L x))

def data (L : Level K) (u : List L.F) := unaries u.length ++ body L u

def bound (m q : ℕ) := m+1 + m*q

theorem bodySize (L : Level K) (a : List L.F) :
    (body L a).length ≤ a.length * FieldTable.size K := by
  induction a with
  | nil => simp [body]
  | cons x a ih =>
    have w : idOf L x < FieldTable.size K := (L.number.symm x).isLt
    have e : (unaries (idOf L x)).length = idOf L x+1 := Format.length_nat _
    rw [body,List.flatMap_cons,← body,List.length_append,e,List.length_cons,Nat.succ_mul]
    omega

theorem dataSize (L : Level K) (a : List L.F) (h : a.length ≤ M) :
    (data L a).length ≤ bound M (FieldTable.size K) := by
  have g : (unaries a.length).length = a.length+1 := Format.length_nat _
  rw [data,List.length_append,g]
  exact Nat.add_le_add (Nat.succ_le_succ h) ((bodySize L a).trans (Nat.mul_le_mul_right _ h))

def Vec (src : S → Data) (L : ∀ s, Level (k s)) (u : ∀ s, List (L s).F) :=
  Output src (fun s => data (L s) (u s))

theorem Vec.pull (p : Vec src L u) {z : X → Data} (g : X → S)
    (h : Output z (fun t => src (g t))) :
    Vec z (fun t => L (g t)) (fun t => u (g t)) :=
  GateTape.post p g h

theorem Vec.parts (p : Vec src L u) : Value src (fun s => (u s).length) ∧
    Output src (fun s => body (L s) (u s)) :=
  GateTape.pass p

theorem empty (src : S → Data) (L : ∀ s, Level (k s)) :
    Vec src L (fun _ => []) := WordPrint.literal _ (unaries 0)

theorem cons (a : Element src L x) (b : Vec src L u) :
    Vec src L (fun s => x s :: u s) :=
  ((b.parts.1.add (constant _ 1)).word.append (Output.append a b.parts.2))

end FccHP.PolyCost
