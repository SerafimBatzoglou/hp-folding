module

public import SquareHP.ReadCenters

/-! Universal tests over unary intervals and branch tests for the decoder. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack Rails
variable {U R : Type} {k : U → R} {x : U → Tape}

variable {p q r : U → Prop} [∀ u, Decidable (p u)] [∀ u, Decidable (q u)]
  [∀ u, Decidable (r u)]

theorem notT (h : Fast k x (fun u => [decide (p u)])) :
    Fast k x (fun u => [decide (¬p u)]) := by
  apply (h.map (!·)).congr
  intro u
  simp

theorem pickT (t : Fast k x (fun u => [decide (p u)]))
    (a : Fast k x (fun u => [decide (q u)])) (b : Fast k x (fun u => [decide (r u)])) :
    Fast k x (fun u => [decide (if p u then q u else r u)]) := by
  apply (t.guard a b).congr
  intro u
  by_cases e : p u <;> simp [e]

theorem iffT (a : Fast k x (fun u => [decide (p u)])) (e : ∀ u, p u ↔ q u) :
    Fast k x (fun u => [decide (q u)]) := by
  apply a.congr
  intro u
  exact congrArg (fun b : Bool => [b]) (decide_eq_decide.mpr (e u))

theorem rangeT {n : U → ℕ} (c : Count k x n) (P : U → ℕ → Prop) [∀ u, DecidablePred (P u)]
    (t : ∀ (V : Type) (f : V → U) (z : V → Tape) (i : V → ℕ),
      Fast (fun v => k (f v)) z (fun v => x (f v)) → Count (fun v => k (f v)) z i →
      Fast (fun v => k (f v)) z (fun v => [decide (P (f v) (i v))])) :
    Fast k x (fun u => [decide (∀ i ∈ Finset.range (n u), P u i)]) := by
  apply iffT (Fast.allFin c (fun u i => P u i.val)
    (fun V f z i => t V f z (fun v => (i v).val)))
  intro u
  simp only [Finset.mem_range,Fin.forall_iff]

scoped instance (Q Z e r : ℤ) (p : Site) : Decidable (Strip.Fits Q Z e r p) := by
  unfold Strip.Fits
  infer_instance

theorem fitsT {Q Z e r : U → ℤ} {p : U → Site} (a : Signed k x Q)
    (b : Signed k x Z) (t : Signed k x e) (c : Signed k x r) (h : Located k x p) :
    Fast k x (fun u => [decide (Strip.Fits (Q u) (Z u) (e u) (r u) (p u))]) :=
  bothT (t.minus.le (h.left.sub c)) (bothT ((h.left.add c).le (a.add t))
    (bothT (t.minus.le (h.right.sub c))
      ((h.right.add c).le (((Signed.const k x 100).mul b).add t))))

end SquareHP.Binary.IO
