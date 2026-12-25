module

public import FccHP.TableUniform

/-! The deterministic local schedule. The same address may occur more than once. -/
@[expose] public section
namespace FccHP.Table
open Expander
variable {A : Type} [Fintype A] [DecidableEq A]

variable {B : Type} [Fintype B] [DecidableEq B] {V : Type}

structure Locations (A B V : Type) where
  left : (A → Bit) → V
  right : (B → Bit) → V
  aux : (A × B → Bit) → V

abbrev Draw (A B : Type) := Masks A × Masks B × Masks (A × B)
abbrev Schedule (A B : Type) := Fin 4 × Fin 3 × Draw A B

namespace Locations
variable (l : Locations A B V) (R : A × B → Bit) (read : V → Bit)

def bridge (m : Draw A B) : Fin 3 → Query V
  | 0 => cross l.left l.aux Prod.fst m.1.1 m.2.2.1
  | 1 => cross l.right l.aux Prod.snd m.2.1.1 m.2.2.1
  | 2 => member l.aux R m.2.2.1

def block : Fin 4 → Fin 3 → Draw A B → Query V
  | 0,j,m => internal l.left m.1 j
  | 1,j,m => internal l.right m.2.1 j
  | 2,j,m => internal l.aux m.2.2 j
  | 3,j,m => l.bridge R m j

def query (k : Schedule A B) := l.block R k.1 k.2.1 k.2.2

def row (i : Fin 4) := avg (fun j => avg (fun m => miss (l.block R i j m) read))

theorem blocks :
    avg (fun k => miss (l.query R k) read) =
    (l.row R read 0 + l.row R read 1 + l.row R read 2 + l.row R read 3)/4 := by
  rw [avg_prod]
  have p (i : Fin 4) : avg (fun k => miss (l.query R (i,k)) read) = l.row R read i := by
    rw [avg_prod]; rfl
  simp only [p,four]

end Locations

end FccHP.Table
