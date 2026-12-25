module

public import CubicHP.StackLargest

/-! Compare two encoded subsets and retain the preferred mask. -/
@[expose] public section
namespace CubicHP.Machine.Stack

namespace Slices
open Amplify
variable {U R : Type} {k : U → R} {x : U → Tape}
    {V : U → Type} [∀ u, DecidableEq (V u)] [∀ u, Fintype (V u)]
    {v : ∀ u, Numbering (V u)} {s t : ∀ u, Finset (V u)}

theorem preferFast (n : Count k x (fun u => (v u).n))
    (a : Fast k x (fun u => setBits (v u) (s u)))
    (b : Fast k x (fun u => setBits (v u) (t u))) :
    Fast k x (fun u => setBits (v u) (prefer (s u) (t u))) := by
  have j := Fast.setCard (v := v) (s := s) n a
  have i := Fast.setCard (v := v) (s := t) n b
  apply ((i.succ.le j).guard a b).congr
  intro u
  simp only [prefer,decide_eq_true_eq,Nat.succ_le_iff]
  split <;> rfl

variable {m : U → ℕ} {p : ∀ u, Fin (m u) → Finset (V u)}

def Reads (k : U → R) (x : U → Tape) {V : U → Type} (v : ∀ u, Numbering (V u))
    (p : ∀ u, Fin (m u) → Finset (V u)) :=
  ∀ (W : Type) (g : W → U) (z : W → Tape) (i : ∀ w, Fin (m (g w))),
    Fast (fun w => k (g w)) z (fun w => x (g w)) →
    Count (fun w => k (g w)) z (fun w => (i w).val) →
    Fast (fun w => k (g w)) z (fun w => setBits (v (g w)) (p (g w) (i w)))

end Slices

end CubicHP.Machine.Stack
