module

public import FccHP.ProgramOps

/-! Select one of a fixed finite family of polynomial-time values by the actual numbering, with no bound on the number of arithmetic compositions. -/
@[expose] public section
namespace FccHP.Program
open Port (endpoint Fast)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k : S → ℕ} {N n m t : ℕ}

theorem sum (f : Fin n → S → ℕ) (p : ∀ j, Value src (f j)) :
    Value src (fun s => ∑ j, f j s) := by
  induction n with
  | zero => simpa using constant src 0
  | succ n ih =>
    have z := ih (fun i => f i.castSucc) (fun _ => p _)
    exact (z.add (p (Fin.last n))).congr fun s => by rw [Fin.sum_univ_castSucc]

def Code (src : S → Data) (e : Number X) (x : S → X) :=
  Value src (fun s => (e.id (x s)).val)

variable {e : Number X} {x : S → X}

theorem Code.lookup (p : Code src e x) (f : X → S → ℕ) (h : ∀ j, Value src (f j)) :
    Value src (fun s => f (x s) s) := by
  unfold Code at p
  have w (j : Fin e.size) := (p.eq (constant src j.val)).mul (h (e.id.symm j))
  refine (sum (fun j : Fin e.size => fun s =>
    flag ((e.id (x s)).val = j.val) * f (e.id.symm j) s) w).congr ?_
  intro s
  simp [flag,Fin.val_inj]

theorem Code.map {Y : Type} (p : Code src e x) (d : Number Y) (f : X → Y) :
    Code src d (fun s => f (x s)) :=
  p.lookup (fun j _ => (d.id (f j)).val) (fun _ => constant src _)

theorem fixed (src : S → Data) (e : Number X) (x : X) :
    Code src e (fun _ => x) := constant src _

end FccHP.Program
