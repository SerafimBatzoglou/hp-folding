module

public import CubicHP.ClauseDegree
import Mathlib.Tactic.Ring.Basic

/-! Threshold source contract from bounded-occurrence formulas.
    Graph extraction and formula rounding are both explicit. -/
@[expose] public section
namespace CubicHP.Clause

variable {J : ℕ} {W : Type} {l m : Fin J → ℕ}
  (D : Threshold.Instance W) (F : ∀ i, Formula (l i) (m i))
  (recover : ∀ i, Assignment (m i) → W)

structure FormulaSource (q B u v : ℕ) : Prop where
  one : 1 ≤ B
  pos : ∀ i, 0 < l i
  bounded : ∀ i, Bounded (F i) B
  complete : ∀ i, (∃ x, D.test u v i.val x = true) →
    ∃ a, ∀ c, TrueAt (F i) a c
  witness : ∀ i, (∃ x, D.test u v i.val x = true) →
    ∀ a, q * (failures (F i) a).card < l i → D.test u v i.val (recover i a) = true

def decode (i : Fin J) (M : Finset (Fin (triples (l i)))) :=
  recover i (assignment (F i) M)

variable (C : ∀ i, Cycle (F i)) {q B u v : ℕ}
theorem matching_source (h : FormulaSource D F recover q B u v) :
    Patch.MatchingSource D (fun i => system (C i)) (decode F recover) (6*q*B) u v := by
  constructor
  · intro i
    have := h.pos i
    unfold size
    omega
  · exact fun i => degree (C i)
  · intro i yes
    obtain ⟨a,ok⟩ := h.complete i yes
    exact complete (C i) ok
  · intro i yes M matchM few
    apply h.witness i yes
    have le := Nat.mul_le_mul_left (6*q) (loss h.one (h.bounded i) matchM)
    rw [← Nat.mul_assoc (6*q) B] at le
    have lt := le.trans_lt few
    rw [Nat.mul_assoc,size] at lt
    omega

theorem graph_source (h : FormulaSource D F recover q B u v) :
    Threshold.Source D (fun i => Patch.graph (covered (C i)))
      (Patch.decode (fun i => system (C i)) (decode F recover)) (672*(6*q*B)) 36 u v :=
  Patch.source _ _ _ (fun i => covered (C i)) (matching_source D F recover C h)

end CubicHP.Clause
