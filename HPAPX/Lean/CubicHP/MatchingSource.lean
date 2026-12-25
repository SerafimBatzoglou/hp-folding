module

public import CubicHP.PaintPerfect
import Mathlib.Tactic.Ring.Basic

/-! Instantiate the threshold graph contract from balanced
    three-dimensional matching with bounded occurrence and recovery. -/
@[expose] public section
namespace CubicHP.Patch
variable {p n : ℕ} (S : System p n)

theorem enough_for_matching {q j a : ℕ} (b : Bounded S)
    (loss : a ≤ 4*j) (few : (672*q)*j < count p n 27) : q*a < n := by
  have lim := graph_size b
  have upper := Nat.mul_le_mul_left (168*q) loss
  rw [show 168*q*a = 168*(q*a) by ring,show 168*q*(4*j) = 672*q*j by ring] at upper
  omega

variable {W : Type} {J : ℕ} {sizes triples : Fin J → ℕ}
  (D : Threshold.Instance W) (T : ∀ i, System (triples i) (sizes i))
  (recover : ∀ i, Finset (Fin (triples i)) → W)

structure MatchingSource (q u v : ℕ) : Prop where
  pos : ∀ i, 0 < sizes i
  bounded : ∀ i, Bounded (T i)
  complete : ∀ i, (∃ x, D.test u v i.val x = true) →
    ∃ M, Matching (T i) M ∧ M.card = sizes i
  witness : ∀ i, (∃ x, D.test u v i.val x = true) →
    ∀ M, Matching (T i) M → q*(sizes i-M.card) < sizes i →
      D.test u v i.val (recover i M) = true

def decode (i : Fin J) (P : Pack (triples i) (sizes i)) :=
  recover i (selected (T i) P)

theorem source {q u v : ℕ} (C : ∀ i, Covered (T i)) (h : MatchingSource D T recover q u v) :
    Threshold.Source D (fun i => graph (C i)) (decode T recover) (672*q) 36 u v := by
  constructor
  · intro i
    have := h.pos i
    unfold count
    omega
  · exact fun i => degree (C i) (h.bounded i)
  · intro i yes
    obtain ⟨M,m,full⟩ := h.complete i yes
    exact perfect (C i) m full
  · intro i yes P pack few
    exact h.witness i yes _ (matching pack)
      (enough_for_matching _ (h.bounded i) (matching_loss pack) few)

end CubicHP.Patch
