module

public import FccHP.PhysicalTip

/-! Predict the target tip at a shifted packet. The prediction succeeds only for the exact one-port and three-port shapes. -/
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

variable {x : S → ℕ → Site} {y : S → Site}

def aim (X : ℕ → Site) (l r : List (ℕ × ℕ)) : Option Site :=
  match l,r with
  | [(_,i)], [_,(_,j),(_,k)] => some (X i + (X k-X j))
  | _,_ => none

theorem predict (a : Path src x) (b : Value src o)
    (H : S → Site → Prop) (h : ∀ y, Place src y → Holds src (fun s => H s (y s)))
    (l r : List (ℕ × ℕ)) :
    Holds src (fun s => ∃ w, aim (x s) (l.map (shift (o s))) (r.map (shift (o s))) = some w ∧ H s w) := by
  have no : Holds src (fun _ => False) := Holds.constant _ _
  cases l with
  | nil => simpa [aim] using no
  | cons i l =>
    cases l with
    | cons => simpa [aim] using no
    | nil =>
      cases r with
      | nil => simpa [aim] using no
      | cons u r =>
        cases r with
        | nil => simpa [aim] using no
        | cons j r =>
          cases r with
          | nil => simpa [aim] using no
          | cons k r =>
            cases r with
            | cons => simpa [aim] using no
            | nil =>
              have z := (pointAt a b i.2).add ((pointAt a b k.2).sub (pointAt a b j.2))
              simpa [aim,shift] using h _ z

theorem siteTest (a : Path src x) (b : Value src o)
    (H : S → Site → Prop) (h : ∀ y, Place src y → Holds src (fun s => H s (y s)))
    (L : Alphabet N M K) (t v : Tag N) {xs : S → List (Tag N)} (u : Fixed src xs) :
    Holds src (fun s => ∃ w, Fold.predict (x s) L t v (o s) (xs s) = some w ∧ H s w) := by
  refine u.value (fun ls s => mark (∃ w, Fold.predict (x s) L t v (o s) ls = some w ∧ H s w)) ?_
  intro ls
  refine Value.congr (predict a b H h (L.ports t 0 ls) (L.ports v 0 ls)) ?_
  intro s
  change _ = mark (∃ w, aim (x s) (L.ports t (o s) ls) (L.ports v (o s) ls) = some w ∧ H s w)
  rw [ports L t (o s),ports L v (o s)]
end FccHP.Physical
