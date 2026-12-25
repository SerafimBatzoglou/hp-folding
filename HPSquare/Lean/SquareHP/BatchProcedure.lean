module

public import SquareHP.RequestedRatio

/-! Total maps directly on threshold graph families. Only the
    definition outside the positive-size domain uses a fallback. -/
@[expose] public section
namespace SquareHP.Bridge
open CubicHP.Threshold CubicHP.Ratios
variable {W : Type} {J A : ℕ} {s : Fin J → ℕ}
  (D : Instance W) (G : ∀ i, CubicHP.Graph (s i))
  (recover : ∀ i, Finset (CubicHP.EdgeTriple (s i)) → W)

def batchAt (r : ℕ) : Procedure W :=
  if p : 0 < total r s then
    ⟨batch G p,convert D G recover p⟩
  else ⟨[],fun _ => D.seed⟩

def procedure (q : ℕ) : Procedure W := batchAt D G recover (parameter q 36 J)

structure IntegerRule (A v r : ℕ) (P : Procedure W) : Prop where
  base : ∀ f, D.ratio A 1 (P.solve f)
  rule : ∀ f, Approx f 1 (2^r) → D.ratio (v+1) v (P.solve f)

theorem assemble_rule {v r : ℕ} (w : Word) (solve : Fold w → W)
    (base : ∀ f, D.ratio A 1 (solve f))
    (near : ∀ f, Approx f 1 (2^r) → D.ratio (v+1) v (solve f)) :
    IntegerRule D A v r ⟨w,solve⟩ := ⟨base,near⟩

theorem known_rule {v q r : ℕ} (h : Ready q 36 J r)
    (pv : 0 < v) (many : tests A v ≤ J) (seed : D.ratio A 1 D.seed)
    (src : Source D G recover q 36 (v+1) v) (p : 0 < total r s) :
    IntegerRule D A v r ⟨batch G p,convert D G recover p⟩ := by
  refine assemble_rule D (batch G p) (convert D G recover p) ?_ ?_
  · intro f
    unfold convert
    exact baseline D (choices G recover p f) seed
  intro f near
  exact transfer D G recover p h pv (Nat.lt_succ_self v) seed many src f (by decide) near

theorem integer_rule {v q r : ℕ} (h : Ready q 36 J r)
    (pv : 0 < v) (many : tests A v ≤ J) (seed : D.ratio A 1 D.seed)
    (src : Source D G recover q 36 (v+1) v) :
    IntegerRule D A v r (batchAt D G recover r) := by
  have j : 0 < J := (Nat.succ_pos (A*v)).trans_le many
  have b := (weights h.big src.pos ⟨0,j⟩).1
  have p : 0 < total r s := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) b
  have eq : batchAt D G recover r = ⟨batch G p,convert D G recover p⟩ := dite_eq_left p
  exact eq.symm ▸ known_rule D G recover h pv many seed src p

theorem from_integer (pa : 0 < A) (q : ℕ) (x : Factor) (P : Procedure W)
    (h : IntegerRule D A (precision A x) (parameter q 36 (tests A (precision A x))) P) :
    Works D x (ratioIso q 36 pa x) P :=
  ⟨fun f => (h.base f).1,fun f good => precision_rule D pa q x f (P.solve f)
    (h.base f) good (h.rule f)⟩

theorem guarantee (pa : 0 < A) (q : ℕ) (x : Factor)
    (size : J = tests A (precision A x))
    (seed : D.ratio A 1 D.seed)
    (src : Source D G recover q 36 (precision A x + 1) (precision A x)) :
    Works D x (ratioIso q 36 pa x) (procedure D G recover q) := by
  subst J
  exact from_integer D pa q x _ (integer_rule D G recover (ready q 36 _)
    (show 0 < precision A x from Nat.succ_pos _) le_rfl seed src)

end SquareHP.Bridge
