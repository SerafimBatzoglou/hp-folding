module

public import FccHP.RotationRows

/-! Use only the fixed seed as a finite table. Both coordinates are bounded-width expressions, even for out-of-range inputs. -/
@[expose] public section
namespace FccHP.Rotation
open Port (endpoint Fast)
open Expander (Seed Powers)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {N D m n t i j q : ℕ} {S : Type} {C : Context S} {k b : ℕ} {V : Type} [DecidableEq V]

def Cost (C : Context S) (k : ℕ) (p : S → Pair) :=
  Num C k (fun s => (p s).1) ∧ Num C k (fun s => (p s).2)

def cellAt (f : Fin n → Fin D → ℕ) (x d : ℕ) :=
  ∑ i, ∑ j, flag (x = i.val) * flag (d = j.val) * f i j

theorem cell_eq (f : Fin n → Fin D → ℕ) (p : Fin n × Fin D) :
    cellAt f p.1.val p.2.val = f p.1 p.2 := by
  simp [cellAt,flag,Fin.val_inj,ite_mul]

def seed (G : Map n D) (x d : ℕ) : Pair :=
  (cellAt (fun i j => (G (i,j)).1.val) x d,cellAt (fun i j => (G (i,j)).2.val) x d)

theorem seed_eq (G : Map n D) (p : Fin n × Fin D) :
    seed G p.1.val p.2.val = nat (G p) := by
  rw [seed,cell_eq _ p,cell_eq _ p]
  rfl

variable {X Y : S → ℕ}

theorem cellCost (f : Fin n → Fin D → ℕ) (p : Num C k X) (r : Num C b Y) :
    Num C (max (max k 1) (max b 1+1)+2) (fun s => cellAt f (X s) (Y s)) := by
  have h (i : Fin n) (j : Fin D) := ((p.eq (const C i.val)).mul (r.eq (const C j.val))).mul
    (const C (f i j))
  have z (i : Fin n) := Net.sum (fun j : Fin D => fun s =>
    flag (X s = i.val) * flag (Y s = j.val) * f i j) (h i)
  exact (Net.sum (fun i => fun s => ∑ j, flag (X s = i.val) * flag (Y s = j.val) * f i j)
    z).widen (by omega)

theorem seedCost (G : Map n D) (p : Num C k X) (r : Num C b Y) :
    Cost C (max (max k 1) (max b 1+1)+2) (fun s => seed G (X s) (Y s)) :=
  ⟨cellCost _ p r,cellCost _ p r⟩

end FccHP.Rotation
