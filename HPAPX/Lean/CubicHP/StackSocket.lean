module

public import CubicHP.StackOccurrencePort

/-! Pack and unpack a varying vertex and a fixed-alphabet socket in the exact pairing order. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Sockets

open Amplify
variable {U R B : Type} {k : U → R} {x : U → Tape}
    {n : U → ℕ} {e : ∀ u, Fin (n u) × B}

def address (b : Numbering B) (n : U → ℕ) (e : ∀ u, Fin (n u) × B) :=
  Games.atIndex (fun u => (Numbering.fin (n u)).pair b) e

theorem pack (b : Numbering B) (t : Count k x (fun u => (e u).1.val))
    (s : Selects k x (fun u => (e u).2)) : Count k x (address b n e) :=
  (s.value fun a => (b.idx a).val).add ((Count.const _ _ b.n).mul t)

theorem split (b : Numbering B) (t : Count k x (address b n e)) :
    Count k x (fun u => (e u).1.val) ∧ Selects k x (fun u => (e u).2) := by
  let j := fun u => finProdFinEquiv ((e u).1,b.idx (e u).2)
  obtain ⟨a,c⟩ := Count.split_fixed b (n := n) (i := j) t
  have eq (u : U) : finProdFinEquiv.symm (j u) = ((e u).1,b.idx (e u).2) :=
    Equiv.symm_apply_apply _ _
  simp only [eq,Equiv.symm_apply_apply] at a c
  exact ⟨a,c⟩

theorem inverse [DecidableEq B] (b : Numbering B)
    (f : ∀ u, Equiv.Perm (Fin (n u) × B)) (len : Count k x n)
    (t : Count k x (address b n e))
    (step : ∀ (V : Type) (g : V → U) (z : V → Tape) (j : ∀ v, Fin (n (g v)) × B),
      Fast (fun v => k (g v)) z (fun v => x (g v)) →
      Count (fun v => k (g v)) z (address b (fun v => n (g v)) j) →
      Count (fun v => k (g v)) z (address b (fun v => n (g v)) (fun v => f (g v) (j v)))) :
    Count k x (address b n (fun u => (f u).symm (e u))) := by
  apply Count.locate _ _ (len.mul (.const _ _ b.n))
  intro V g z j src idx
  apply ((step V g z j src idx).eq (Pins.count_from t src)).congr
  intro v
  simp [address,Games.atIndex,Equiv.eq_symm_apply,← Fin.ext_iff]

end CubicHP.Machine.Stack.Sockets
