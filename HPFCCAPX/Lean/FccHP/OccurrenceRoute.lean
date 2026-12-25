module

public import FccHP.OccurrenceCost

/-! The three scalar readers at a copy, and their joint specification in the order used by the equality wiring. -/
@[expose] public section
namespace FccHP.Occurrence
open GraphTape (encode)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data Field unary rows finite)
variable {N v m n t i j r : ℕ} {S : Type} {C : Context S} {k b : ℕ} {V : Type} [DecidableEq V]

def groups (a : Data) (z : ℕ) := copies a (owner a z)
def rank (a : Data) (z : ℕ) := seen a (owner a z) z

theorem readers :
    Reader owner ∧ Reader groups ∧ Reader rank ∧ (∀ v, Reader (fun a i => select a v i)) := by
  have z := (lengths home).1
  have p := ownerCost z
  exact ⟨scalar p (by decide),scalar (copiesCost p) (by decide),
    scalar (seenCost p z) (by decide),fun v => scalar (selectCost (const home v) z) (by decide)⟩

variable (B : System N) (z : Normalize.Copy B.tests N)

def localIndex : Fin (Normalize.width (Normalize.owner B.src) (Normalize.owner B.src z)) :=
  (Normalize.number (Normalize.owner B.src) (Normalize.owner B.src z)).symm ⟨z,rfl⟩

theorem ranked :
    rank (encode B) z.val = (localIndex B z).val ∧
    groups (encode B) z.val = Normalize.width (Normalize.owner B.src) (Normalize.owner B.src z) ∧
    Normalize.index (Normalize.owner B.src) (Normalize.owner B.src z) (localIndex B z) = z := by
  rw [rank,groups,Occurrence.exact B z,slot B z _ rfl,copies_eq]
  refine ⟨rfl,rfl,?_⟩
  rw [Normalize.index,localIndex,Equiv.apply_symm_apply]

end FccHP.Occurrence
