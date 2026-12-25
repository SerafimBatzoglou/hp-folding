module
public import TriAPX.VariableProduct

/-! A uniform family of sorted formula tapes, with a parameter bound
on its length. Compute the prescribed radix, weights and copy counts. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack Patch

structure BatchTime {U R : Type} (k : U → R) (x : U → Tape) {n : U → ℕ}
    (B : ∀ u, Batch (n u)) : Prop where
  levels : Count k x n
  bound : ParameterBound k n
  read : ∀ (W : Type) (f : W → U) (z : W → Tape) (i : ∀ w, Fin (n (f w))),
    Fast (fun w => k (f w)) z (fun w => x (f w)) →
    Count (fun w => k (f w)) z (fun w => (i w).val) →
    Ready (fun w => k (f w)) z (fun w => (B (f w)).F (i w))

namespace BatchTime
variable {U V R : Type} {k : U → R} {x : U → Tape} {n : U → ℕ}
  {B : ∀ u, Batch (n u)} (h : BatchTime k x B)
include h

theorem pull {f : V → U} {z : V → Tape}
    (src : Fast (fun w => k (f w)) z (fun w => x (f w))) :
    BatchTime (fun w => k (f w)) z (fun w => B (f w)) :=
  ⟨Pins.count_from h.levels src,h.bound.pull f,fun W g y i t =>
    h.read W (f ∘ g) y i (t.trans (src.pull g))⟩

theorem rows : Counts k x (fun u => (B u).m) :=
  fun W f z i src idx => (h.read W f z i src idx).len

theorem vars : Counts k x (fun u => (B u).v) :=
  fun W f z i src idx => (h.read W f z i src idx).vars

variable (G : GapParameters)

theorem tag : Count k x (fun u => G.maxTag (n u)) :=
  (Count.const _ _ (88+2*Code.palette)).add
    ((Count.const _ _ (4*1*1)).mul (h.levels.mul (.const _ _ G.period)).succ)

theorem radix : Count k x (fun u => (G.weights (n u)).radix) := by
  have cost := (Count.const _ _ 8).mul
    (((Count.const _ _ 4).mul (h.tag G)).add (.const _ _ 6))
  exact ((((Count.const _ _ (4*(164*G.d*G.g))).mul cost).mul h.levels)).add (.const _ _ 2)

theorem weight (i : ∀ u, Fin (n u)) (a : Count k x (fun u => (i u).val)) :
    Count k x (fun u => (G.weights (n u)).weight (i u)) :=
  (h.bound.mono (m := fun u => n u-1-(i u).val) (fun _ => by omega)).power
    (h.radix G) (h.levels.pred.sub a)
    (fun u => lt_of_lt_of_le (by decide : 0 < 2) (G.weights (n u)).base)

theorem copies : Counts k x (fun u => (G.weights (n u)).copies (B u).m) := by
  intro W f z i src a
  have b := h.pull src
  exact (b.weight G i a).mul (b.rows.except b.levels b.bound i a)

end BatchTime
end TriAPX.Program
