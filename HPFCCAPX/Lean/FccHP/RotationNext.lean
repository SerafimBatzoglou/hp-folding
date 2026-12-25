module

public import FccHP.RotationGrowCost

/-! Build the next table, and prove agreement including the final renaming by the power identity. -/
@[expose] public section
namespace FccHP.Rotation
open Port (endpoint Fast)
open Expander (Seed Powers)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {N D m n t i j q : ℕ} {S : Type} {C : Context S} {k b : ℕ} {V : Type} [DecidableEq V]

def build (H : Seed q) (a : Data) :=
  let m := get a 1 * q^8
  unaries (get a 0) ++ (unaries m ++ rows (fun i : Fin (m*q^4) => lifted H a i.val))

theorem fields (N : ℕ) (G : Map n D) :
    get (table N G) 0 = N ∧ get (table N G) 1 = n := by
  rw [table,Port.head,Port.tail _ 0,Port.head]
  exact ⟨rfl,rfl⟩

theorem build_eq (H : Seed q) (N : ℕ) (G : Map n (q^4)) :
    build H (table N G) = table N (Expander.grow H G) := by
  have p := fields N G
  unfold build
  rw [p.1,p.2]
  dsimp only
  unfold table
  congr 3
  funext i
  exact grow_eq N H G (finProdFinEquiv.symm i)

theorem rename (e : n = m) (N : ℕ) (G : Map n D) :
    table N (Expander.rename (finCongr e) (Equiv.refl _) G) = table N G := by
  subst m
  rfl

theorem advance (H : Seed q) (N t : ℕ) :
    build H (table N (Expander.tower H t)) = table N (Expander.tower H (t+1)) := by
  rw [build_eq]
  conv => rhs; rw [Expander.tower,rename]

end FccHP.Rotation
